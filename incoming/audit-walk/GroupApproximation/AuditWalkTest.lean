import Lean
import GroupApproximation.Sofic.ManuscriptKazhdanTransport

/-! Not for the library: the walks of the new kernel audit beside the old ones. -/

open Lean Meta Elab Command

namespace AuditWalkTest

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

/-- The names that were compiled in this library.  Nothing that was compiled
before it can mention one of its names, so a walk that looks for such a name
need not go into Mathlib. -/
def ours (env : Environment) (names : List Name) : Array Name :=
  (names.filter (inCorpusModule env `GroupApproximation)).toArray

/-- Everything of this library in the dependency closure of `root`.  The walk
visits types and proof terms alike -- the same reachability the kernel's axiom
collector uses. -/
def dependencies (env : Environment) (root : Name) : Std.HashSet Name :=
  reach env (fun ci => ours env ci.getUsedConstantsAsSet.toList) #[root]

/-- Everything of this library that can be reached from `seeds`, unfolding through
the type *and* the value of everything it meets.  Same reachability as
`dependencies`; what differs is where the quarantine seeds it -- see
`statementConstants`. -/
def reachableFrom (env : Environment) (seeds : List Name) : Std.HashSet Name :=
  reach env (seeds := seeds.toArray) fun ci =>
    -- A structure's own `ConstantInfo` mentions only the constants of
    -- its *sort*, so a package reached only through a field would be
    -- invisible without this: the fields live in the constructor's
    -- type.  `MainTheoremData D` names `FournierFacioDefectData` this
    -- way and no other.
    let ctors := match ci with
      | .inductInfo iv => iv.ctors
      | _ => []
    ours env (ci.getUsedConstantsAsSet.toList ++ ctors)

/-- The constants of a declaration's **type**, which is where the quarantine
walk starts.  Seeding at the declaration itself would drag in its proof term,
and a proof term is allowed to mention a package: it would have had to build
one, and the kernel has already checked the conclusion. -/
def statementConstants (env : Environment) (n : Name) : List Name :=
  match env.find? n with
  | some ci => ci.type.getUsedConstants.toList
  | none => []

/-- Axiom-closure traversal state. -/
structure AxiomState where
  visited : NameSet := {}
  axioms : Array Name := #[]

/-- Walk the transitive closure of `c` through the environment, accumulating
axioms.

Written out rather than calling `Lean.CollectAxioms.collect`, which this
toolchain's module system does not export to downstream code -- the public
`Lean.collectAxioms` wrapper is exported, but it allocates a fresh visited set
per call, and the whole point here is to sweep thousands of roots against ONE
shared set.  Per-root closures over a corpus this size are quadratic and do not
finish. -/
partial def collectFrom (env : Environment) (c : Name) : StateM AxiomState Unit := do
  unless (← get).visited.contains c do
    modify fun s => { s with visited := s.visited.insert c }
    match env.find? c with
    | some (.axiomInfo v) =>
        modify fun s => { s with axioms := s.axioms.push c }
        v.type.getUsedConstants.forM (collectFrom env)
    | some ci =>
        ci.type.getUsedConstants.forM (collectFrom env)
        if let some val := valueOf? ci then
          val.getUsedConstants.forM (collectFrom env)
        if let .inductInfo v := ci then
          v.ctors.forM (collectFrom env)
    | none => pure ()

/-- Axioms reachable from `roots`, sharing one visited set so the sweep over
the whole corpus stays a single traversal. -/
def oldAxiomClosure (env : Environment) (roots : Array Name) : Array Name :=
  (((roots.forM (collectFrom env)).run {}).2).axioms

/-- Old: every constant reachable from `seeds`, unfolding through the type *and*
the value of everything it meets.  Same reachability as `closureContainsGo`;
what differs is where the quarantine seeds it -- see `statementConstants`. -/
partial def oldReachableFrom (env : Environment) (visited : NameSet) :
    List Name → NameSet
  | [] => visited
  | n :: rest =>
    if visited.contains n then oldReachableFrom env visited rest
    else
      let visited := visited.insert n
      match env.find? n with
      | some ci =>
          -- A structure's own `ConstantInfo` mentions only the constants of
          -- its *sort*, so a package reached only through a field would be
          -- invisible without this: the fields live in the constructor's
          -- type.  `MainTheoremData D` names `FournierFacioDefectData` this
          -- way and no other.
          let ctors := match ci with
            | .inductInfo iv => iv.ctors
            | _ => []
          oldReachableFrom env visited
            (ci.getUsedConstantsAsSet.toList ++ ctors ++ rest)
      | none => oldReachableFrom env visited rest

/-- Was `n` compiled in a module of the corpus source tree?

Membership is deliberately by module, not namespace.  A project file may
open `Algebra`, `Ring`, or any other namespace; that must not let its
declarations escape the audit. -/
def oldInCorpusModule (env : Environment) (moduleRoot : Name) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx =>
      match env.header.moduleNames[idx.toNat]? with
      | some m => m.getRoot == moduleRoot
      | none => false
  | none => false

/-- Old: everything that `closureContainsGo` went through. -/
partial def oldDependencies (env : Environment) (visited : NameSet) : List Name → NameSet
  | [] => visited
  | n :: rest =>
    if visited.contains n then oldDependencies env visited rest
    else
      match env.find? n with
      | some ci => oldDependencies env (visited.insert n) (ci.getUsedConstantsAsSet.toList ++ rest)
      | none => oldDependencies env (visited.insert n) rest

/-- As in scripts/StatementClosure.lean. -/
def moduleOf? (env : Environment) (n : Name) : Option Name :=
  match env.getModuleIdxFor? n with
  | some idx => env.header.modules[idx.toNat]?.map (·.module)
  | none => none

/-- Do both hold the same names, looking at this library only if `inside`? -/
def agree (env : Environment) (inside : Bool) (old : List Name) (new : Std.HashSet Name) : Bool :=
  let old := if inside then old.filter (inCorpusModule env `GroupApproximation) else old
  old.length == new.size && old.all new.contains

run_cmd do
  let env ← getEnv
  let root := ``GroupApproximation.KazhdanAsymptoticCommutant.manuscriptKazhdanTransport
  let t0 ← IO.monoMsNow
  let old := (oldDependencies env {} [root]).toList
  logInfo m!"old walk of one route guard: {old.length} constants"
  let t1 ← IO.monoMsNow
  let new := dependencies env root
  logInfo m!"new walk of one route guard: {new.size} constants"
  let t2 ← IO.monoMsNow
  for n in old do
    let was := oldInCorpusModule env `GroupApproximation n
    unless inCorpusModule env `GroupApproximation n == was &&
        ((moduleOf? env n).map Name.getRoot == some `GroupApproximation) == was do
      throwError "{n}: the two tests for the library differ"
  let s0 ← IO.monoMsNow
  let all : Nat := env.constants.fold (init := 0) fun k n _ =>
    if inCorpusModule env `GroupApproximation n then k + 1 else k
  logInfo m!"{all} names of the library among all"
  let s1 ← IO.monoMsNow
  logInfo m!"ms: {old.length} names tested both ways {s0 - t2}, all names of the environment {s1 - s0}"
  unless agree env true old new do throwError "route guards: the walks differ"
  for n in [`GroupApproximation.UltraproductModelConstruction.rowMat_conjDouble_mulVec,
      `GroupApproximation.ProperProjectionCompression.unitary_conjugate_eq_of_absorbs] do
    unless new.contains n do throwError "route guard: {n} is not found"
  let seeds := statementConstants env root
  let oldQ := (oldReachableFrom env {} seeds).toList
  let newQ := reachableFrom env seeds
  unless !newQ.isEmpty && agree env true oldQ (newQ.filter (inCorpusModule env `GroupApproximation)) do
    throwError "quarantine: the walks differ"
  let t3 ← IO.monoMsNow
  let oldA := (((#[root].forM (collectFrom env)).run {}).2)
  logInfo m!"old axiom walk: {oldA.visited.toList.length} constants"
  let t4 ← IO.monoMsNow
  let newA := reach env uses #[root]
  logInfo m!"new axiom walk: {newA.size} constants"
  let t5 ← IO.monoMsNow
  unless agree env false oldA.visited.toList newA do throwError "axioms: the walks differ"
  let key := fun (ns : Array Name) => (ns.qsort Name.lt).toList
  let core ← collectAxioms root
  let t6 ← IO.monoMsNow
  unless key oldA.axioms == key (axiomClosure env #[root]) && key core == key oldA.axioms do
    throwError "axioms: {key oldA.axioms}, {key (axiomClosure env #[root])}, {key core}"
  logInfo m!"axioms {key core}; Classical.choice used by {usersOf env newA ``Classical.choice}"
  logInfo m!"ms: guard {t1 - t0} -> {t2 - t1}, axioms {t4 - t3} -> {t5 - t4}, collectAxioms {t6 - t5}"

end AuditWalkTest
