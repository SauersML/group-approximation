import Mathlib

/-!
# Agents in groups know their text but not their place: definitions and statements

This file contains the definitions and the four statements, and no proofs. It follows the page
`research/agents-in-groups-know-their-text-but-not-their-place.md`.

**The picture.** A group `G` is a country, and its elements are the *places*. A traveller, the
*agent*, stands at a place `g` and is not told which one. A few places `c 0, c 1, ...`, the *marks*,
are known to it. The only thing that it can do to find out where it is, is to ask questions of one
kind: "if I multiply these marks and my own place in this order, do I get `1`?" Each answer is yes
or no. Everything else that it does is computing.

**The definitions, in the order of the text.**

* `Word`, `value`: words in some letters and their inverses, and the element that a word spells.
* `Name`, `Generates`, `HasMap`: names of places; every place has a name; there is an algorithm that
  says which names name the place `1` (the word problem is solvable).
* `Question`, `Yes`: the questions, and when the answer is yes.
* `Agent`, `Agent.next`, `Moment`: an agent is a program. It gets the list of the answers so far,
  and nothing else, and computes its next move.
* `StopsWith`, `EndsWith`: the two ways to give an answer. In the first, the agent stops. In the
  second, "in the limit", it may change its mind finitely often and need not know when it is right.
* `Description`, `Recognisable`, `HasMirror`: what can be said about a place by such questions.
* `FindsItself`, `NamesItselfInTheLimit`, `FollowsRules`, `HasListOfDescriptions`: what it means
  that an agent knows its place, and that it can follow rules about its own text and its own place.

The four statements are `SelfKnowledge`, `OneMarkIsNotEnough` with `GeneratingMarksAreEnough`,
`EnoughRoom` and `RightButNotSure`. Small tests of the definitions are in the file `Tests`.

**What the page says and this file does not state.**

* That an agent can have its own text. In general form this is `exists_agent` in the file `Runs`:
  for every partial computable `P` with two arguments, the text of an agent and a list of answers,
  there is an agent `e` whose next move after the answers `h` is `P e h`.
* That an agent can go to another place, `u(c, g)`. A question about the new place is a question
  about `g`, so this gives nothing more; `yes_after_walk` in the file `Tests` says so.
* That every place in `H`, the group that the marks generate, is recognisable, and that a
  recognisable place has no mirror. These are `recognisable_of_mem` and
  `Recognisable.not_hasMirror` in the file `Tests`.
* That `p` has no mirror if and only if no isomorphism `<H, p> → <H, p'>` fixes the marks and takes
  `p` to a place `p' ≠ p`. This is not proved in these files. For isomorphisms of the whole group
  with itself, `hasMirror_of_mulEquiv` in the file `Mirrors` gives one direction.
* The examples with Thompson's groups `V` and `F`.
-/

namespace AgentsInGroups

/-! ## Words, names and maps -/

/-- A word in the letters `α` and their inverses. The pair `(a, true)` is the letter `a`, and
`(a, false)` is its inverse. -/
abbrev Word (α : Type) := List (α × Bool)

/-- The element of the group that a word spells, if the letter `a` stands for the element `f a`. -/
def value {G : Type*} [Group G] {α : Type} (f : α → G) (w : Word α) : G :=
  (w.map fun l => if l.2 then f l.1 else (f l.1)⁻¹).prod

/-- A *name* is a word in the numbers `0, ..., n - 1`. They stand for `n` fixed elements
`s 0, ..., s (n - 1)` of the group; the place with the name `v` is `value s v`. A place has many
names. -/
abbrev Name (n : ℕ) := Word (Fin n)

/-- The elements `s 0, ..., s (n - 1)` generate the group: every place has a name. -/
def Generates {G : Type*} [Group G] {n : ℕ} (s : Fin n → G) : Prop :=
  ∀ g : G, ∃ v : Name n, value s v = g

/-- There is a *map* of the group: an algorithm that says for every name whether it names the
place `1`. In the usual words, the word problem is solvable. Two names `v` and `w` name the same
place if and only if the name "`v`, then `w` backwards" names `1`, so the algorithm also says which
names name the same place. -/
def HasMap {G : Type*} [Group G] {n : ℕ} (s : Fin n → G) : Prop :=
  ComputablePred fun v : Name n => value s v = 1

/-! ## What an agent can ask -/

/-- A *question* is a word in the letters `x` and `c 0, ..., c (k - 1)` and their inverses. The
letter `none` is `x`, the unknown place of the one who asks, and `some i` is the mark `c i`. -/
abbrev Question (k : ℕ) := Word (Option (Fin k))

/-- The answer to the question `q` at the place `g` is yes: the word `q` spells `1` when `x` stands
for `g`. -/
def Yes {G : Type*} [Group G] {k : ℕ} (c : Fin k → G) (g : G) (q : Question k) : Prop :=
  value (fun o : Option (Fin k) => o.elim g c) q = 1

/-! ## What an agent is -/

/-- A *move* of an agent. It says something of type `A` (this is written on its board and replaces
what was there), and then it either asks a question, `some q`, or stops, `none`. -/
abbrev Move (A : Type) (k : ℕ) := A × Option (Question k)

/-- An *agent* is a program. `Nat.Partrec.Code` is Mathlib's programming language for numbers; its
programs compute exactly the partial recursive functions, that is, everything that a program in any
other language can compute. The text of the agent is this program. -/
abbrev Agent := Nat.Partrec.Code

/-- The next move of the agent `e` after it has heard the answers `h`, the oldest answer first. This
is what the program computes from the list `h`; lists and moves are coded by numbers in the standard
way. If the program does not halt on `h`, or if its output is not the code of a move, there is no
next move.

The list of answers is all that the agent gets. It needs no other memory, because it can compute
again what it thought before. -/
def Agent.next (A : Type) [Primcodable A] (k : ℕ) (e : Agent) (h : List Bool) : Part (Move A k) :=
  (e.eval (Encodable.encode h)).bind fun m => Part.ofOption (Encodable.decode (α := Move A k) m)

section Runs

variable (A : Type) [Primcodable A] {G : Type*} [Group G] {k : ℕ} (c : Fin k → G) (g : G)

open Classical in
/-- The agent `e`, standing at the place `g`, comes to a moment at which the answers so far are `h`.
At the beginning there are no answers. If its next move asks the question `q`, the true answer to
`q` at `g` is added at the end of the list. -/
inductive Moment (e : Agent) : List Bool → Prop
  | start : Moment e []
  | ask {h : List Bool} {a : A} {q : Question k} (before : Moment e h)
      (move : (a, some q) ∈ e.next A k h) : Moment e (h ++ [decide (Yes c g q)])

/-- The agent `e`, standing at the place `g`, stops, and `a` is what it says when it stops. -/
def StopsWith (e : Agent) (a : A) : Prop :=
  ∃ h, Moment A c g e h ∧ (a, none) ∈ e.next A k h

/-- The agent `e`, standing at the place `g`, is right *in the limit* with `a`: it always comes to a
next move, and from some moment `h₀` on it says `a` in every move. It may stop or go on forever, and
it need not know that the moment `h₀` has come. -/
def EndsWith (e : Agent) (a : A) : Prop :=
  (∀ h, Moment A c g e h → (e.next A k h).Dom) ∧
    ∃ h₀, Moment A c g e h₀ ∧
      ∀ h, Moment A c g e h → h₀ <+: h → ∀ m ∈ e.next A k h, m.1 = a

end Runs

/-! ## What can be said about a place -/

section Places

variable {G : Type*} [Group G] {n k : ℕ} (s : Fin n → G) (c : Fin k → G)

/-- A *description* is a finite list of questions with prescribed answers. -/
abbrev Description (k : ℕ) := List (Question k × Bool)

/-- The description `D` is true at `g`: every question in it has the prescribed answer there. -/
def TrueAt (D : Description k) (g : G) : Prop :=
  ∀ d ∈ D, Yes c g d.1 ↔ d.2 = true

/-- The place `p` is *recognisable*: some description is true at `p` and at no other place. -/
def Recognisable (p : G) : Prop :=
  ∃ D : Description k, ∀ g, TrueAt c D g ↔ g = p

/-- The place `p` *has a mirror*: another place gives the same answers to all questions. -/
def HasMirror (p : G) : Prop :=
  ∃ p' ≠ p, ∀ q : Question k, Yes c p' q ↔ Yes c p q

/-- The subgroup generated by the marks: the places that can be built from the marks. -/
abbrev marked : Subgroup G := Subgroup.closure (Set.range c)

/-! ## What it means to know one's place -/

/-- Some agent *finds itself*: from every place `g` it stops with a name of `g`. -/
def FindsItself : Prop :=
  ∃ e : Agent, ∀ g : G, ∃ v : Name n, value s v = g ∧ StopsWith (Name n) c g e v

/-- Some agent names its place in the limit: from every place `g` it is right in the limit with one
name of `g`. -/
def NamesItselfInTheLimit : Prop :=
  ∃ e : Agent, ∀ g : G, ∃ v : Name n, value s v = g ∧ EndsWith (Name n) c g e v

/-- *Every rule about oneself can be followed.* A rule is a computable function `F` of two
arguments, the text `e` of an agent and a name `v` of its place. It must depend on `v` only through
the place. For every such rule there is an agent `e` that stops at every place `value s v` with
`F e v`, where `e` is its own text. The values of the rule are numbers, which can code anything. -/
def FollowsRules : Prop :=
  ∀ F : Agent → Name n → ℕ, Computable₂ F →
    (∀ e v w, value s v = value s w → F e v = F e w) →
      ∃ e : Agent, ∀ v : Name n, StopsWith ℕ c (value s v) e (F e v)

/-- There is a computable list of pairs, a name `v` and a description `D`, such that every place
occurs in the list, and each `D` is true at the place with the name `v` only. -/
def HasListOfDescriptions : Prop :=
  ∃ L : ℕ → Name n × Description k, Computable L ∧
    (∀ g : G, ∃ i, value s (L i).1 = g) ∧
      ∀ i, ∀ g : G, TrueAt c (L i).2 g ↔ g = value s (L i).1

open Classical in
/-- Some agent answers the question "am I at `p`?" correctly at every place, and stops. -/
def CanBeSure (p : G) : Prop :=
  ∃ e : Agent, ∀ g : G, StopsWith Bool c g e (decide (g = p))

open Classical in
/-- Some agent answers the question "am I at `p`?" correctly in the limit at every place. -/
def CanBeRight (p : G) : Prop :=
  ∃ e : Agent, ∀ g : G, EndsWith Bool c g e (decide (g = p))

/-! ## The four statements -/

/-- **Theorem 1 (what self-knowledge gives).** For a group in which every place has a name and which
has a map:

1. some agent answers "am I at `p`?" correctly everywhere and stops, if and only if `p` is
   recognisable;
2. some agent answers it correctly in the limit, if and only if `p` has no mirror;
3. some agent finds itself, if and only if every rule about oneself can be followed, if and only if
   there is a computable list of descriptions of all places;
4. some agent names its place in the limit, if and only if no place has a mirror. -/
def SelfKnowledge : Prop :=
  Generates s → HasMap s →
  (∀ p, CanBeSure c p ↔ Recognisable c p) ∧
  (∀ p, CanBeRight c p ↔ ¬ HasMirror c p) ∧
  (FindsItself s c ↔ FollowsRules s c) ∧
  (FindsItself s c ↔ HasListOfDescriptions s c) ∧
  (NamesItselfInTheLimit s c ↔ ∀ p, ¬ HasMirror c p)

/-- **Theorem 2 (one mark is never enough).** If the group is not abelian and any two marks commute,
in particular if there is one mark, then some place has a mirror, and no agent names its place from
everywhere, not even in the limit. -/
def OneMarkIsNotEnough : Prop :=
  (∃ a b : G, a * b ≠ b * a) → (∀ i j, c i * c j = c j * c i) →
    (∃ p, HasMirror c p) ∧ ¬ FindsItself s c ∧ ¬ NamesItselfInTheLimit s c

/-- **Theorem 2, second part.** If every place has a name and the marks generate the group, some
agent finds itself. -/
def GeneratingMarksAreEnough : Prop :=
  Generates s → marked c = ⊤ → FindsItself s c

/-- **Theorem 3 (enough room to look around).** Let every place have a name, let the group have a
map, and let it act faithfully by homeomorphisms on a Hausdorff space `X`. Suppose that for every
nonempty open set `U` some `h ≠ 1` in the subgroup of the marks moves points of `U` only. Then no
place has a mirror, and some agent names its place in the limit from every place. -/
def EnoughRoom (X : Type*) [TopologicalSpace X] [T2Space X] [MulAction G X] [FaithfulSMul G X]
    [ContinuousConstSMul G X] : Prop :=
  Generates s → HasMap s →
  (∀ U : Set X, IsOpen U → U.Nonempty → ∃ h ∈ marked c, h ≠ 1 ∧ ∀ x ∉ U, h • x = x) →
    (∀ p, ¬ HasMirror c p) ∧ NamesItselfInTheLimit s c

end Places

/-- **Theorem 4 (right in the end, but sure only inside the subgroup of the marks).** There are a
group with three generators and a map, and two marks that do not generate it, such that no place has
a mirror, and the recognisable places are exactly those that can be built from the marks.

So some agent names its place in the limit from every place. But the places `p` for which some agent
can answer "am I at `p`?" everywhere and stop are only those in the subgroup of the marks. -/
def RightButNotSure : Prop :=
  ∃ (G : Type) (_ : Group G) (s : Fin 3 → G) (c : Fin 2 → G),
    Generates s ∧ HasMap s ∧ marked c ≠ ⊤ ∧
    (∀ p, ¬ HasMirror c p) ∧
    (∀ p, Recognisable c p ↔ p ∈ marked c) ∧
    NamesItselfInTheLimit s c ∧
    ∀ p, CanBeSure c p ↔ p ∈ marked c

end AgentsInGroups
