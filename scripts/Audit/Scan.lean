import Lean
import Audit.DeclFilter

/-!
# Detectors that read the elaborated environment

Adapted from gnomon's `proofs/validation/code/Check.lean` and the budget list
at the head of its `check.py`.  The scans here are the ones that transfer to a
pure proof corpus; gnomon's genetics-specific budgets (conventions, regimes,
equilibria, domain-named arithmetic) do not, and its differential and
metamorphic tiers compare Lean against a shipped Rust implementation, which
this repository does not have.

WHY THIS IS A LEAN METAPROGRAM AND NOT A GREP.  Every question below is about
what a proof TERM is, or about what the kernel actually accepted, and neither
exists in the source text.  gnomon records that three separate text scans of
one such question returned 2, 16 and 3 hits with no overlap in names, and that
one of them reported a word out of a docstring as a theorem.  Lean is
whitespace-insensitive and its proofs are not a regular language; the
environment is the only authority.

## The scans

  AXIOM            transitive axiom closure outside classical Lean's three.
  LITERATURE_INPUT a premise, alias, embedded conclusion, or structure field
                   carrying a tagged transcription of an external theorem.
                   This is the laundering check: it follows definitional and
                   constructor closure instead of guessing from whether an
                   ordinary relation happens to have a closed example.
  TAUTOLOGY        the conclusion is syntactically one of the premises.
                   `theorem P_of_P (h : P) : P := h` has a clean axiom report.
  UNCONDITIONAL    a name promising an unconditional result on a type that
                   still carries Prop premises.
  INSTANCE_PREMISE a Prop-valued instance or implicit binder: an assumption
                   written in a syntax that hides it from the signature's
                   reader.
  EMPTY_PREMISE    a premise of an empty type, also behind a class such as
                   `[Fact False]` or `[Nonempty Empty]`; the theorem is vacuous.
  TRIVIAL          the conclusion is `True`.
  UNCOMPUTABLE_WITNESS  "there is no algorithm" for a predicate made from a
                   function that is only asserted to exist, with nothing that
                   says the function is computable.  The two-element group
                   satisfies such a statement.
  UNUSED           a binder occurring in neither the rest of the type nor the
                   accepted proof term.  KNOWN LOWER BOUND: `omega`, `linarith`
                   and `simp_all` splice every hypothesis in scope into the
                   certificate they emit, so a hypothesis they did not need
                   still occurs in the term and is invisible here.  There is no
                   false-positive direction: occurrence-freedom in a term the
                   kernel accepted proves the binder is deletable.
  DUPLICATE        one proposition proved twice under two names, anywhere in the
                   library; only counted.
  RFL              the proof term is literally `Eq.refl`.
  STALE_DISCLAIMER a docstring describing the result as conditional, on a
                   statement that carries no Prop premise to be conditional
                   ON.  See `mentionsConditionality` for why this scan is
                   here and not in `check.py`.
-/

open Lean Meta Elab Command

namespace Audit

/-- One finding.  There is no severity field: whether a finding fails the run
is decided by `Finding.fails` below, from its tag and its declaration alone. -/
structure Finding where
  tag : String
  decl : Name
  detail : String
  deriving Inhabited

/-- The three rules of style.  Since 17 December 2026 they fail the run only for an
advertised result; for every other lemma they are counted.  None of them can hide
anything about truth: RFL says that a lemma holds by definition, ASSUMPTION_INSTANCE
that a premise is written in brackets, and UNUSED that a premise is not needed.  The
calibration pins this list and the next one, so a rule cannot be added here alone. -/
def countedUnlessAdvertised : List String := ["ASSUMPTION_INSTANCE", "RFL", "UNUSED"]

/-- Repeated statements never fail the run, since 17 December 2026: a paper or a page
of notes gives a sentence a name of its own, and that is no fault.  The log lists the
advertised results that have a twin. -/
def onlyCounted : List String := ["DUPLICATE"]

/-- Does this finding fail the run?  `advertised` says which declarations are
advertised results; a lemma that becomes one is under the strict rules at once. -/
def Finding.fails (advertised : Name → Bool) (f : Finding) : Bool :=
  !onlyCounted.contains f.tag &&
    (!countedUnlessAdvertised.contains f.tag || advertised f.decl)

/-- Was `n` compiled in a module of the corpus source tree?

Membership is deliberately by module, not namespace.  A project file may
open `Algebra`, `Ring`, or any other namespace; that must not let its
declarations escape the audit. -/
def inCorpusModule (env : Environment) (moduleRoot : Name) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx =>
      match env.header.modules[idx.toNat]? with
      | some m => m.module.getRoot == moduleRoot
      | none => false
  | none => false

/-- Every hand-written declaration of the corpus, taken from the environment
rather than from a list, so a new module cannot escape the audit by not being
mentioned anywhere. -/
def corpusNames (env : Environment) (root : Name) : Array Name :=
  env.constants.fold (init := #[]) fun acc n _ =>
    if inCorpusModule env root n && userWritten env n then acc.push n else acc

/-- Strip leading binders, returning the body.

A theorem with binders stores its proof as `fun a b c ↦ Eq.refl _`, so testing
the head of the whole value asks whether a LAMBDA is `Eq.refl`, which is never
true.  gnomon records that the first version of its rfl scan did exactly this
and reported a clean-looking 0 of 0. -/
partial def stripLams : Expr → Expr
  | .lam _ _ b _ => stripLams b
  | .mdata _ b => stripLams b
  | e => e

/-- The value of a declaration.

NOT `ConstantInfo.value?`, which returns `none` for THEOREMS on this toolchain
even though the proof term is present and reachable by matching `.thmInfo`
directly.  Every scan that reads a proof term went silent when it trusted
`value?` -- including the axiom traversal, which stopped descending through
proofs entirely and would therefore have reported a clean closure for a corpus
with an admitted proof.  `scripts/Calibrate.lean` caught this, and it now
asserts the descent explicitly. -/
def valueOf? : ConstantInfo → Option Expr
  | .thmInfo v => some v.value
  | .defnInfo v => some v.value
  | .opaqueInfo v => some v.value
  | _ => none

/-! ## AXIOM -/

/-- The constants that a declaration rests on: those of its type and of its value
or proof, and for an inductive type its constructors. -/
def uses (ci : ConstantInfo) : Array Name :=
  let inType := ci.type.getUsedConstants
  let inAll := match valueOf? ci with
    | some v => inType ++ v.getUsedConstants
    | none => inType
  match ci with
  | .inductInfo v => inAll ++ v.ctors.toArray
  | _ => inAll

/-- Everything that can be reached from `seeds`, when each constant leads on to
`next` of it.

One walk for all seeds together.  A walk of its own for each declaration goes
through Mathlib again every time, and with a library of this size that does not
finish.  A constant is marked when it is put on the pile, so it lies there at
most once and the pile stays smaller than the environment. -/
def reach (env : Environment) (next : ConstantInfo → Array Name)
    (seeds : Array Name) : Std.HashSet Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut pile : Array Name := #[]
  for n in seeds do
    unless seen.contains n do
      seen := seen.insert n
      pile := pile.push n
  while !pile.isEmpty do
    let top := pile.back!
    pile := pile.pop
    if let some ci := env.find? top then
      for n in next ci do
        unless seen.contains n do
          seen := seen.insert n
          pile := pile.push n
  return seen

/-- The axioms among the constants of `seen`. -/
def axiomsAmong (env : Environment) (seen : Std.HashSet Name) : Array Name :=
  seen.fold (init := #[]) fun acc n =>
    match env.find? n with
    | some (.axiomInfo _) => acc.push n
    | _ => acc

/-- Axioms reachable from `roots`, through types and proof terms alike. -/
def axiomClosure (env : Environment) (roots : Array Name) : Array Name :=
  axiomsAmong env (reach env uses roots)

/-- Members of `seen` that use `target` themselves, capped: the point is to name
a place to start reading, not to enumerate every debtor. -/
def usersOf (env : Environment) (seen : Std.HashSet Name) (target : Name)
    (cap : Nat := 5) : Array Name :=
  seen.fold (init := #[]) fun acc n =>
    if acc.size < cap && ((env.find? n).map uses |>.getD #[]).contains target then
      acc.push n
    else acc

def axiomScan (env : Environment) (names : Array Name) (allowed : List Name) :
    Array Finding := Id.run do
  let seen := reach env uses names
  let mut out := #[]
  for a in axiomsAmong env seen do
    unless allowed.contains a do
      out := out.push
        { tag := "AXIOM", decl := a,
          detail := s!"used by {(usersOf env seen a).toList}" }
  return out

/-! ## Shared expression classifiers -/

/-- Head constant of a type, if it has one. -/
def headConst? (e : Expr) : Option Name := e.getAppFn.constName?

/-- Prop-valued classes that are smuggled ASSUMPTIONS rather than ordinary
mathematical structure.

The distinction matters and getting it wrong cost this scan its first real
verdict.  `Finite` is `class Finite (α : Sort*) : Prop`, so a positive control
stated as `theorem isLEF_of_finite (G) [Group G] [Finite G] : IsLEF G` has a
Prop argument in its telescope -- and a rule that says "any Prop argument means
this is conditional" therefore reports `IsLEF` as never established, which is
precisely backwards: that theorem is the thing that establishes it.  A theorem
about a finite group is not assuming finite groups exist, it is naming the
category it is stated in.

A theorem carrying `[Fact (p < 1)]`, by contrast, IS assuming `p < 1`.  So an
instance binder counts as an obligation only when its class is one of these.
Written as unresolved name literals because this module must not import the
corpus or Mathlib. -/
def assumptionClasses : List Name := [`Fact, `Nonempty, `Inhabited]

/-- Prose describing a result as not yet established.

WHY THIS SCAN MOVED OUT OF `check.py`.  The source-text version asked only
whether a comment contains one of these words, and on this corpus that is a
question with four answers and no way to grade them: `glTwo_eq_elementary`
says "conditional on the rose-graph `K₁` input" and takes
`(hscalar : ScalarReduction _)` as a hypothesis, so the prose is exactly
right.  A text scan cannot see that hypothesis, so its only green state was
one where a true sentence had been deleted -- a gate that pays for silence
with documentation is worse than no gate.

The environment can see both halves, so the question becomes decidable and
sharper than the original: prose claiming conditionality on a statement with
NO Prop premise to be conditional on.  That is the disclaimer that is
genuinely stale, and it is the one worth failing a run over.

COVERAGE DROPPED IN THE MOVE, stated rather than left to be discovered:
module docstrings (`/-! ... -/`) belong to no declaration and are invisible
here, and so is prose on a `def`.  `BinaryLeavittDiagonal.lean`'s module
docstring was one of the four original hits, and is no longer checked by
anything. -/
def disclaimerPhrases : List String :=
  ["conditional", "proposed", "not proved", "unproved",
   "not yet proved", "assumed rather than", "remains an assumption"]

/-- Case-insensitive substring test against `disclaimerPhrases`.  `splitOn`
rather than a regex because Lean has no regex and this needs none. -/
def occurrenceCount (text needle : String) : Nat :=
  (text.splitOn needle).length - 1

def mentionsConditionality (s : String) : Bool :=
  let lower := s.toLower
  disclaimerPhrases.any fun p =>
    let hits := occurrenceCount lower p
    -- "unconditional(ly)" contains "conditional"; a substring hit inside a
    -- word that asserts the opposite is not a disclaimer.
    let shielded := occurrenceCount lower ("un" ++ p)
    -- "Conditional expectation" is a standard operator-algebraic noun, not
    -- a disclaimer about proof status.  Count it precisely instead of deleting
    -- the word "conditional" from otherwise useful documentation.
    let technical := if p == "conditional" then
      occurrenceCount lower "conditional expectation"
    else 0
    hits > shielded + technical

/-! ## Per-declaration shape scans -/

/-- Words that promise the HEADLINE result, not merely an existence statement.

`exists` and `_not_` were here and produced 1195 findings on a 5269-declaration
corpus, which is not a gate, it is a mailing list.  Lean's naming convention is
`exists_foo_of_bar` for conditional lemmas, so "exists" in a name carries no
claim at all; `_not_` fares the same.  What the root docstring actually
promises is that no CONDITIONAL result is advertised as THE existence theorem,
so these are the words that only a headline claim would use. -/
def claimWords : List String :=
  ["unconditional", "nonsofic", "theorema", "theoremb"]

/-- Declared directly in the corpus root namespace, i.e. `Corpus.foo` and not
`Corpus.Sub.foo`.  Headline results live at the root; the deep namespaces are
machinery, where a claim word is describing the subject matter rather than
making a claim. -/
def isHeadlineName : Name → Bool
  | .str (.str .anonymous _) _ => true
  | _ => false

/-- Does this name promise the headline result?

Matched against the LAST COMPONENT, never the full name.  Matching
`n.toString` tests the NAMESPACE too, and this corpus is called
`GroupApproximation` -- so the claim word "nonsofic" matched every single
declaration at the root and the scan reported 99 of them, `mul_mem_tableDomain`
first.  A corpus named after its own headline claim makes that mistake
invisible in the count and obvious in the first example. -/
def promisesClaim (n : Name) : Bool :=
  isHeadlineName n &&
    (match n with
     | .str _ f => claimWords.any fun w ↦ (f.toLower.splitOn w).length > 1
     | _ => false)

/-- Empty types: a premise of one makes the theorem vacuous. -/
def emptyTypes : List Name := [``False, ``Empty, ``PEmpty]

/-- The empty type that makes a premise impossible: the premise itself, or the
argument of a class that asks for an element of it, as in `[Fact False]`. -/
def emptyPremise? (t : Expr) : Option Name :=
  let known (e : Expr) := (headConst? e).filter emptyTypes.contains
  (known t).or <|
    if (headConst? t).any assumptionClasses.contains then t.getAppArgs.findSome? known
    else none

/-- Positions of `forallE` binders whose variable does not occur in the rest of
the TYPE.  Index 0 is outermost. -/
partial def typeUnused : Expr → Nat → Array (Nat × Name) → Array (Nat × Name)
  | .forallE nm _ b _, i, acc =>
      typeUnused b (i + 1) (if b.hasLooseBVar 0 then acc else acc.push (i, nm))
  | _, _, acc => acc

/-- Positions of `lam` binders unused in the proof TERM, and how many binders
the term abstracts.

The count matters.  A term may be eta-short of its type's telescope, and a
binder the term never abstracts is passed on to whatever the term reduces to
rather than discarded, so positions at or beyond the count are not reported.
That is the conservative direction. -/
partial def valUnused : Expr → Nat → Array Nat → (Array Nat × Nat)
  | .lam _ _ b _, i, acc =>
      valUnused b (i + 1) (if b.hasLooseBVar 0 then acc else acc.push i)
  | _, i, acc => (acc, i)

/-- Deliberate, by Lean's own convention for an intentionally unused binder --
the leading underscore its `unusedVariables` linter respects.  That keeps the
scan silent with no allow-list, and makes the underscore an admission a
reader can grep for rather than a way around the check. -/
def deliberate (n : Name) : Bool := n.toString.startsWith "_"

def declScan (env : Environment) (names : Array Name) : MetaM (Array Finding) := do
  let mut out := #[]
  let mut seen := 0
  for n in names do
    let some ci := env.find? n | continue
    unless (match ci with | .thmInfo _ => true | _ => false) do continue
    -- What `inferType` remembers of one theorem is of little use for the next one,
    -- and for the whole library it does not fit into the memory of the machine.
    seen := seen + 1
    if seen % 256 == 0 then resetCache

    -- TAUTOLOGY / UNCONDITIONAL / INSTANCE_PREMISE / EMPTY_PREMISE / TRIVIAL
    let shape ← forallTelescope ci.type fun args body ↦ do
      let mut taut := false
      let mut propPremise := false
      let mut hidden : Array Name := #[]
      let mut empty : Array Name := #[]
      for a in args do
        let t ← inferType a
        -- Before the next line: `Empty` is a type and not a proposition.
        if let some h := emptyPremise? t then empty := empty.push h
        unless ← isProp t do continue
        propPremise := true
        if t == body then taut := true
        -- Only instance-syntax ASSUMPTIONS.  Flagging every implicit Prop
        -- binder reported 256 declarations, nearly all of them ordinary
        -- side conditions written `{h : a ≠ b}` so they can be inferred from
        -- later arguments -- normal Lean, not smuggled content.
        let fv := a.fvarId!
        let bi := (← fv.getDecl).binderInfo
        if bi == .instImplicit &&
            (headConst? t |>.map assumptionClasses.contains |>.getD false) then
          hidden := hidden.push (← fv.getUserName)
      return (taut, propPremise, hidden, empty, body.isConstOf ``True)
    let (taut, propPremise, hidden, empty, trivialConcl) := shape

    if taut then
      out := out.push
        { tag := "TAUTOLOGY", decl := n,
          detail := "the conclusion is syntactically one of the premises" }
    let promisesUnconditional := promisesClaim n
    if propPremise && promisesUnconditional then
      out := out.push
        { tag := "UNCONDITIONAL", decl := n,
          detail := "the name promises an unconditional result; the type carries \
Prop premises" }
    unless hidden.isEmpty do
      out := out.push
        { tag := "ASSUMPTION_INSTANCE", decl := n,
          detail := s!"assumptions in instance syntax: {hidden.toList}" }
    unless empty.isEmpty do
      out := out.push
        { tag := "EMPTY_PREMISE", decl := n,
          detail := s!"premise of an empty type {empty.toList}: vacuously true" }
    if trivialConcl then
      out := out.push
        { tag := "TRIVIAL", decl := n, detail := "concludes `True`" }

    -- STALE_DISCLAIMER.  `propPremise` is the whole test: a docstring may call
    -- a result conditional exactly when the type says what it is conditional
    -- on.  Without that guard this is the text scan again, and it fires on
    -- four accurate sentences.
    if let some doc ← findDocString? env n then
      if mentionsConditionality doc && !propPremise then
        out := out.push
          { tag := "STALE_DISCLAIMER", decl := n,
            detail := "the docstring describes the result as conditional or \
unproved; the statement carries no Prop premise to be conditional on" }

    -- UNUSED
    let some val := valueOf? ci | continue
    let deadType := typeUnused ci.type 0 #[]
    let (deadVal, lams) := valUnused val 0 #[]
    let dead := deadType.filter fun (i, nm) ↦
      i < lams && deadVal.contains i && !deliberate nm
    unless dead.isEmpty do
      out := out.push
        { tag := "UNUSED", decl := n,
          detail := s!"binders occurring in neither the rest of the type nor the \
proof term: {(dead.map Prod.snd).toList}" }

    -- RFL
    -- Both spellings.  `rfl` is its own constant (`theorem rfl := Eq.refl a`),
    -- and which one survives elaboration depends on how the proof was written;
    -- testing only `Eq.refl` reports a clean-looking 0 of 0 on a corpus full of
    -- `:= rfl`.
    let head := (stripLams val).getAppFn
    if head.isConstOf ``Eq.refl || head.isConstOf ``rfl then
      -- A `@[simp]` lemma proved by `rfl` is a deliberate API lemma -- it makes
      -- a definitional fact available to `simp`, which is the whole reason to
      -- state it.  96 of the corpus's hits were exactly that (`_apply`,
      -- `_val`, `_coe`).  The interesting case is an ordinary theorem, stated
      -- as though it had content, that holds by definition.
      unless (← getSimpTheorems).isLemma (.decl n) do
        out := out.push
          { tag := "RFL", decl := n,
            detail := "non-simp theorem whose proof term is `Eq.refl`" }
  return out

/-! ## DUPLICATE -/

/-- Theorems with the same statement, compared over all of `names` at once.  Two
statements are the same if they agree up to the names of variables and the kind of
brackets.  A group of `k` theorems gives `k - 1` findings, and the advertised results
of the group are among them, so that each of them is named with its twins. -/
def duplicateScan (env : Environment) (names : Array Name)
    (advertised : Name → Bool := fun _ ↦ false) : Array Finding := Id.run do
  let mut groups : Std.HashMap Expr (Array Name) := {}
  for n in names do
    let some (.thmInfo v) := env.find? n | continue
    groups := groups.insert v.type ((groups.getD v.type #[]).push n)
  let mut out := #[]
  for (_, group) in groups do
    unless group.size > 1 do continue
    let byName := group.qsort fun a b ↦ a.toString < b.toString
    let ordered := byName.filter (!advertised ·) ++ byName.filter advertised
    for n in ordered.extract 1 ordered.size do
      let twins := (byName.filter (· != n)).toList.map toString
      out := out.push
        { tag := "DUPLICATE", decl := n,
          detail := s!"same statement as {", ".intercalate twins}" }
  return out

/-! ## LITERATURE_INPUT

Whether a premise is ordinary
mathematics or a transcription of someone's Theorem 4.1 is not a property of
the expression.  So the roster of transcriptions is CONFIG, owned by the
driver under the same custody as `allowedAxioms`, and this scan enforces a
ban: no user-written corpus declaration may take a tagged proposition as a
premise, and none may embed one in its conclusion except to prove it outright
(a conclusion whose head constant is itself tagged-reaching -- proving the
proposition, or an alias of it, is mathematics, not assumption).

Laundering is defeated by closure, not spelling: the ban extends to every
corpus constant from whose type, body, or constructor types a tagged name is
reachable, so an `abbrev` alias, a wrapper structure carrying the
transcription as a field, and a definition mentioning it in its body are all
exactly as banned as the name itself.

Population is by MODULE, not namespace: a corpus file can open any namespace
it likes, so membership is decided by where the declaration was compiled,
which the author of a corpus file cannot spoof. -/

/-- Corpus constants from which some tagged name is reachable through types,
bodies, and constructor types.  Always contains the tagged names themselves.
Propagation stays inside the corpus modules: nothing compiled before the
corpus can mention a corpus name, so the restriction loses nothing. -/
def taggedClosure (env : Environment) (moduleRoot : Name) (tagged : List Name) :
    NameSet := Id.run do
  let entries : Array (Name × Array Name) :=
    env.constants.fold (init := #[]) fun acc n ci =>
      if inCorpusModule env moduleRoot n then
        let m := ci.type.getUsedConstants
        let m := match valueOf? ci with
          | some v => m ++ v.getUsedConstants
          | none => m
        -- An inductive does not mention its constructors; add them, so a
        -- structure is contaminated when a field type is.
        let m := match ci with
          | .inductInfo v => m ++ v.ctors.toArray
          | _ => m
        acc.push (n, m)
      else acc
  let mut contaminated : NameSet := {}
  for t in tagged do contaminated := contaminated.insert t
  let mut changed := true
  while changed do
    changed := false
    for (n, ms) in entries do
      unless contaminated.contains n do
        if ms.any contaminated.contains then
          contaminated := contaminated.insert n
          changed := true
  return contaminated

/-- The types of the leading-`∀` premises.  Structural, not `MetaM`: the scan
must run on the Mathlib-free plants. -/
partial def premiseTypes : Expr → Array Expr
  | .forallE _ t b _ => #[t] ++ premiseTypes b
  | .mdata _ b => premiseTypes b
  | _ => #[]

/-- The body after the leading-`∀` telescope. -/
partial def conclusionOf : Expr → Expr
  | .forallE _ _ b _ => conclusionOf b
  | .mdata _ b => conclusionOf b
  | e => e

def literatureScan (env : Environment) (moduleRoot : Name)
    (tagged : List Name) : Array Finding := Id.run do
  if tagged.isEmpty then return #[]
  let contaminated := taggedClosure env moduleRoot tagged
  let corpus : Array (Name × ConstantInfo) :=
    env.constants.fold (init := #[]) fun acc n ci =>
      if inCorpusModule env moduleRoot n && userWritten env n then
        acc.push (n, ci)
      else acc
  let mut out := #[]
  for (n, ci) in corpus do
    let hit? := (premiseTypes ci.type).findSome? fun t =>
      t.getUsedConstants.find? contaminated.contains
    if let some bad := hit? then
      out := out.push
        { tag := "LITERATURE_INPUT", decl := n,
          detail := s!"premise mentions `{bad}`, which is or unfolds to a \
tagged literature transcription: the result is conditional on a theorem this \
corpus does not prove" }
    else
      let concl := conclusionOf ci.type
      let headTagged := match headConst? concl with
        | some h => contaminated.contains h
        | none => false
      if !headTagged then
        if let some bad := concl.getUsedConstants.find? contaminated.contains then
          out := out.push
            { tag := "LITERATURE_INPUT", decl := n,
              detail := s!"conclusion embeds `{bad}`, which is or unfolds to a \
tagged literature transcription, under a connective rather than proving it \
outright" }
  return out

/-! ## UNCOMPUTABLE_WITNESS

`∃ w : ℕ → G, ¬ ComputablePred fun n => w n = 1` reads like "the word problem
of `G` has no algorithm".  It says nothing about `G`: let `w n` be `1` when the
`n`th program halts and some `g ≠ 1` when it does not.  The two-element group
satisfies it.  The function has to be computable for the sentence to mean what
its name says, so a witness of this kind needs `Computable w` beside it.

Seven statements of this corpus had this fault until December 2026, one of them
a headline theorem.  Every one was proved, with a clean axiom report, and no
other scan here could see it.

The scan reports a function `w` that is only asserted to exist, when

* some `¬ P q` with `P` on the first roster has a `q` that mentions `w`, and
* no term whose head is on the second roster mentions `w`.

Both rosters are the driver's, so that this module needs no Mathlib.

KNOWN LOWER BOUND.  A function hidden in a structure, or a claim hidden behind
a definition of its own, is not seen.  `∃ p : ℕ → Prop, ¬ ComputablePred p` is
left alone on purpose: that is an honest existence statement. -/

/-- Does some subterm of `e` satisfy `p`?  `p` is told how many binders were
crossed on the way, so that it can recognise the variable the walk began with. -/
partial def someSubterm (p : Expr → Nat → Bool) (e : Expr) (k : Nat) : Bool :=
  p e k ||
    match e with
    | .app f a => someSubterm p f k || someSubterm p a k
    | .lam _ t b _ => someSubterm p t k || someSubterm p b (k + 1)
    | .forallE _ t b _ => someSubterm p t k || someSubterm p b (k + 1)
    | .letE _ t v b _ =>
        someSubterm p t k || someSubterm p v k || someSubterm p b (k + 1)
    | .mdata _ b => someSubterm p b k
    | .proj _ _ b => someSubterm p b k
    | _ => false

/-- Is the head constant of `e` on this roster? -/
def headIn (roster : List Name) (e : Expr) : Bool :=
  match headConst? e.consumeMData with
  | some h => roster.contains h
  | none => false

/-- A type of functions with values in a type of data: `ℕ → G`, but neither
`ℕ → Prop` nor a family of types.  Arguments in `Fin n` do not count: a function
on `Fin n` is a finite list, for example of generators, and hides nothing. -/
partial def isDataFunction : Expr → Bool
  | .mdata _ t => isDataFunction t
  | .forallE _ a b _ =>
      if headConst? a.consumeMData == some ``Fin then isDataFunction b
      else !(conclusionOf b).isSort
  | _ => false

/-- `¬ P q` with `P` on the roster and the variable `k` in `q`. -/
def deniesAlgorithm (undecided : List Name) (e : Expr) (k : Nat) : Bool :=
  match e with
  | .app (.const c _) q =>
      c == ``Not && headIn undecided q && q.hasLooseBVar k
  | _ => false

/-- The functions that `e` asserts to exist, uses in a claim that there is no
algorithm, and nowhere calls computable. -/
partial def uncomputableWitnesses (undecided effective : List Name) :
    Expr → Array Name
  | .app f a =>
      let here : Array Name :=
        match f, a with
        | .app (.const c _) t, .lam w _ b _ =>
            if c == ``Exists && isDataFunction t
                && someSubterm (deniesAlgorithm undecided) b 0
                && !someSubterm
                  (fun s k => headIn effective s && s.hasLooseBVar k) b 0 then
              #[w]
            else #[]
        | _, _ => #[]
      here ++ uncomputableWitnesses undecided effective f
        ++ uncomputableWitnesses undecided effective a
  | .lam _ t b _ =>
      uncomputableWitnesses undecided effective t
        ++ uncomputableWitnesses undecided effective b
  | .forallE _ t b _ =>
      uncomputableWitnesses undecided effective t
        ++ uncomputableWitnesses undecided effective b
  | .mdata _ b => uncomputableWitnesses undecided effective b
  | _ => #[]

/-- What a declaration states: the type of a theorem, the body of a definition
of a proposition.  A definition of anything else states nothing. -/
def statementOf? : ConstantInfo → Option Expr
  | .thmInfo v => some v.type
  | .defnInfo v =>
      if (conclusionOf v.type).isProp then some v.value else none
  | _ => none

def uncomputableWitnessScan (env : Environment) (names : Array Name)
    (undecided effective : List Name) : Array Finding := Id.run do
  let mut out := #[]
  for n in names do
    let some ci := env.find? n | continue
    let some s := statementOf? ci | continue
    unless s.getUsedConstants.any undecided.contains do continue
    let found := uncomputableWitnesses undecided effective s
    unless found.isEmpty do
      out := out.push
        { tag := "UNCOMPUTABLE_WITNESS", decl := n,
          detail := s!"asserts that there is no algorithm for a predicate made \
from {found.toList}, and nothing says that this function is computable; a \
trivial example satisfies such a statement" }
  return out

/-! ## Driver -/

def allScans (env : Environment) (root : Name) (allowed : List Name) :
    MetaM (Array Finding) := do
  let names := corpusNames env root
  let mut out := axiomScan env names allowed
  out := out ++ (← declScan env names) ++ duplicateScan env names
  return out

end Audit
