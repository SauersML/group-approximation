import GroupApproximation.FlipWalk.Statement

/-!
# The branch-rotation chain on cladograms: the statement

An `n`-cladogram is a rooted tree with leaves `1, …, n` and binary splits, without an order of the two
branches. It is written here as the family of its clusters: the cluster of an edge is the set of all
leaves below the edge. The clusters of a cladogram are nonempty, any two of them are nested or
disjoint, and the family is maximal with this property. There are `2 n - 1` of them, one for each
edge; the edge at the root belongs to the set of all leaves.

One step of the chain of David Aldous ("Mixing Times for the Branch-Rotation Chain on Cladograms (or
the Triangulation Walk)", 2003) cuts one of the `2 n - 2` edges that are not the edge at the root, at
its upper end. The two other edges at this point merge into one edge `e`. The part that was cut off is
glued to the middle of one of the at most 4 edges next to `e`, each with the chance `1 / 4`; with the
remaining chance nothing changes.

Such a step takes one cluster out and puts another one in. Let `D` be the cluster that goes, let `E`
and `F` be the two halves of `D`, let `s` be the other branch at the upper end of the edge of `D`, and
let `E ∪ s` be the new cluster. There are exactly three ways to do this: cut `E` and glue it to `s`,
cut `s` and glue it to `E`, or cut `F` and glue it to the edge above `D ∪ s`. So each exchange of one
cluster has the probability `3 * (1 / (2 n - 2)) * (1 / 4) = 3 / (8 (n - 1))`.

This file has only the definitions and the statements, no proofs of them. The statement with `log n`
is proved in the file `CladoMain`, the one with `n ^ (3/2 + ε)` in `Power.Final`. The step "cut and
glue" itself is defined in `LiteralStatement`; `Literal` proves that for `n ≥ 2` it has the matrix
`rotation n`.
-/

set_option autoImplicit false

namespace GroupApproximation.FlipWalk

open Finset Filter

/-- One of the two sets contains the other one, or they are disjoint. -/
def Nested {α : Type*} (A B : Finset α) : Prop :=
  A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

/-- The clusters of a rooted binary tree with the leaves `S`: a maximal family of nonempty subsets of
`S`, any two of them nested or disjoint. -/
structure IsCladogram {α : Type*} (S : Finset α) (T : Finset (Finset α)) : Prop where
  subset : ∀ A ∈ T, A ⊆ S
  nonempty : ∀ A ∈ T, A.Nonempty
  nested : ∀ A ∈ T, ∀ B ∈ T, Nested A B
  maximal : ∀ A : Finset α, A ⊆ S → A.Nonempty → (∀ B ∈ T, Nested A B) → A ∈ T

/-- The cladograms with `n` labelled leaves. -/
abbrev Cladogram (n : ℕ) : Type :=
  {T : Finset (Finset (Fin n)) // IsCladogram univ T}

/-- `T'` arises from `T` by one exchange: one cluster is taken out and another one is put in. -/
def IsExchange {n : ℕ} (T T' : Cladogram n) : Prop :=
  (T.1 \ T'.1).card = 1 ∧ (T'.1 \ T.1).card = 1

noncomputable instance fintype_cladogram (n : ℕ) : Fintype (Cladogram n) :=
  Fintype.ofFinite _

open Classical in
/-- The transition matrix of the branch-rotation chain. Each exchange has the probability
`3 / (8 (n - 1))`; with the remaining probability nothing changes. -/
noncomputable def rotation (n : ℕ) : Matrix (Cladogram n) (Cladogram n) ℝ := fun T T' =>
  if T = T' then 1 - ∑ T'', if IsExchange T T'' then 3 / (8 * ((n : ℝ) - 1)) else 0
  else if IsExchange T T' then 3 / (8 * ((n : ℝ) - 1)) else 0

/-- For all large `n` the branch-rotation chain on the cladograms with `n` leaves has a relaxation
time of at least `c * n ^ (3/2) * log n`. -/
def RotationSlowerThanThreeHalves : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    c * (n : ℝ) ^ (3 / 2 : ℝ) * Real.log n ≤ relaxationTime (rotation n)

/-- There are `c > 0` and `ε > 0` such that for all large `n` the branch-rotation chain on the
cladograms with `n` leaves has a relaxation time of at least `c * n ^ (3/2 + ε)`. -/
def RotationSlowerByAPower : Prop :=
  ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
    c * (n : ℝ) ^ (3 / 2 + ε : ℝ) ≤ relaxationTime (rotation n)

/-- The upper bound that the problem asks for, for this chain: the relaxation time is at most of order
`n ^ (3/2)`. -/
def RotationAtMostThreeHalves : Prop :=
  ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, relaxationTime (rotation n) ≤ C * (n : ℝ) ^ (3 / 2 : ℝ)

end GroupApproximation.FlipWalk
