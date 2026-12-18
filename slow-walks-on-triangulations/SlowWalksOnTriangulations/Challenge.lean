/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Random walks on triangulations and on cladograms: is the relaxation time of order `n ^ (3/2)`?

David Aldous, *Mixing Times for the Branch-Rotation Chain on Cladograms (or the Triangulation Walk)*,
item 4 of "Some Open Problems", May 2003, about two chains:

> In each chain it is easy to show (by the usual technique of applying the variational characterization
> of λ2 to a suitable test function) that the relaxation is at least order n^{3/2} as n → ∞. PROBLEM.
> For each chain, show that the relaxation time is at most order n^{3/2}.

Number and date are those of the collection of 2003 (`problems_old.pdf` on the author's web site); the
same text without them is `clad-mix.pdf` there.

The two theorems below give a larger lower bound, one for each chain: there are `c > 0` and `ε > 0`
such that the relaxation time is at least `c * n ^ (3/2 + ε)` for all large `n`. So it is not at most
of order `n ^ (3/2)`, for either chain.

## Vocabulary

Matrices, finite sets and sums, suprema, real powers and "for all large `n`" (`∀ᶠ n in atTop`) are
Mathlib's. The notions special to this problem are defined here. The relaxation time is
`1 / (1 - λ₂)`, as in the source; `λ₂` is the second largest eigenvalue, not the second largest
absolute value.

* The *triangulation walk*: the states are the triangulations of a convex polygon with `n` corners. A
  step takes out one of the `n - 3` diagonals, each with the same chance, and puts in the other
  diagonal of the quadrilateral that is left.
* The *branch-rotation chain*: the states are the rooted binary trees with leaves `1, …, n`, without
  an order of the two branches. A step cuts one of the `2 n - 2` edges that are not the edge at the
  root, each with the same chance, at its upper end; the two other edges there merge into one edge
  `e`. The part that was cut off is glued to the middle of one of the at most four edges next to `e`,
  each with the chance `1 / 4`; with the remaining chance nothing changes. The edge at the root is the
  edge above the topmost branch point; its cluster is the set of all leaves. It is never cut, but a
  part can be glued to it.

## Scope, mismatches and limitations

* A tree is written as the family of its clusters: the cluster of an edge is the set of all leaves
  below it. These families are exactly the maximal families of nonempty sets of leaves in which any
  two sets are nested or disjoint.
* The leaves are `0, …, n - 1` and the corners are `0, …, n - 1`.
* Each theorem has its own `c` and `ε`; the smaller ones serve for both. No value of `ε` is given.
* The theorems are about the relaxation time only, not about the mixing time.
* If `1 - λ₂` were zero or negative, the quotient would be zero or negative in Lean, and the bound
  would be false. So the theorems also contain that `λ₂ < 1` for all large `n`.
* The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
* No human expert has reviewed this work; see `README.md` and
  `formalization.yaml` for how it was made.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `SlowWalksOnTriangulations/Challenge.lean` and `SlowWalksOnTriangulations/Defs.lean`)

set_option autoImplicit false

namespace SlowWalksOnTriangulations

open Finset Filter

/-! ### The relaxation time -/

/-- The second largest eigenvalue `λ₂` of a symmetric matrix with row sums 1. The constants are an
eigenvector for the eigenvalue 1; `λ₂` is the largest eigenvalue that has an eigenvector orthogonal
to the constants. So eigenvalues are counted with multiplicity. If there is at most one state, the set
is empty and the value is 0. Both matrices below are symmetric, and their rows have the sum 1 for
`n ≥ 4` (`walk`) and for `n ≥ 2` (`cutAndGlue`). -/
noncomputable def secondEigenvalue {α : Type*} [Fintype α] (P : Matrix α α ℝ) : ℝ :=
  sSup {l : ℝ | ∃ f : α → ℝ, f ≠ 0 ∧ ∑ x, f x = 0 ∧ P.mulVec f = l • f}

/-- The relaxation time `1 / (1 - λ₂)`. -/
noncomputable def relaxationTime {α : Type*} [Fintype α] (P : Matrix α α ℝ) : ℝ :=
  1 / (1 - secondEigenvalue P)

/-! ### The triangulation walk -/

/-- The diagonals of the convex polygon with corners `0, 1, …, n - 1` in this cyclic order. A
diagonal is written as the pair of its ends, the smaller one first. Neighbouring corners are joined
by a side; the pairs `(a, a + 1)` and `(0, n - 1)` are therefore left out. -/
def diagonals (n : ℕ) : Finset (ℕ × ℕ) :=
  (range n ×ˢ range n).filter fun d => d.1 + 2 ≤ d.2 ∧ ¬(d.1 = 0 ∧ d.2 + 1 = n)

/-- Two diagonals cross if their four ends are different and alternate around the polygon. -/
def Cross (c d : ℕ × ℕ) : Prop :=
  (c.1 < d.1 ∧ d.1 < c.2 ∧ c.2 < d.2) ∨ (d.1 < c.1 ∧ c.1 < d.2 ∧ d.2 < c.2)

/-- A triangulation: a set of diagonals, no two of them cross, and no further diagonal can be added
without a crossing. -/
structure IsTriangulation (n : ℕ) (T : Finset (ℕ × ℕ)) : Prop where
  subset : T ⊆ diagonals n
  noncrossing : ∀ c ∈ T, ∀ d ∈ T, ¬Cross c d
  maximal : ∀ d ∈ diagonals n, (∀ c ∈ T, ¬Cross c d) → d ∈ T

/-- The triangulations of the polygon with `n` corners. -/
abbrev Triangulation (n : ℕ) : Type :=
  {T : Finset (ℕ × ℕ) // IsTriangulation n T}

/-- `T'` arises from `T` by one flip: one diagonal is taken out and another one is put in. -/
def IsFlip {n : ℕ} (T T' : Triangulation n) : Prop :=
  (T.1 \ T'.1).card = 1 ∧ (T'.1 \ T.1).card = 1

/-- There are only finitely many triangulations of a polygon. -/
instance finite_triangulation (n : ℕ) : Finite (Triangulation n) :=
  Finite.of_injective
    (fun T : Triangulation n => (⟨T.1, mem_powerset.2 T.2.subset⟩ : (diagonals n).powerset))
    fun _ _ h => Subtype.ext (congrArg (fun S => S.1) h)

/-- The finite sums over all triangulations. -/
noncomputable instance fintype_triangulation (n : ℕ) : Fintype (Triangulation n) :=
  Fintype.ofFinite _

open Classical in
/-- The transition matrix of the triangulation walk. Each flip has the probability `1 / (n - 3)`: a
triangulation has `n - 3` diagonals, and each of them has exactly one flip. For `n ≤ 3` there is no
diagonal, and the matrix is zero. -/
noncomputable def walk (n : ℕ) : Matrix (Triangulation n) (Triangulation n) ℝ :=
  fun T T' => if IsFlip T T' then 1 / ((n : ℝ) - 3) else 0

/-! ### The branch-rotation chain on cladograms -/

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

/-- The finite sums over all cladograms. -/
noncomputable instance fintype_cladogram (n : ℕ) : Fintype (Cladogram n) :=
  Fintype.ofFinite _

variable {α : Type*} [DecidableEq α]

/-- In a cladogram `T`: the edges of `A` and of `B` are the two lower edges at a branch point. The
upper edge at this point is the edge of `A ∪ B`. -/
def Siblings (T : Finset (Finset α)) (A B : Finset α) : Prop :=
  A ∈ T ∧ B ∈ T ∧ Disjoint A B ∧ A ∪ B ∈ T

/-- In a cladogram `T`: the edges of `A` and of `B` are two different edges at the same branch
point. Both are lower edges there, or `B` is the upper edge, or `A` is the upper edge. -/
def Adjacent (T : Finset (Finset α)) (A B : Finset α) : Prop :=
  Siblings T A B ∨ (∃ C, Siblings T A C ∧ B = A ∪ C) ∨ ∃ C, Siblings T B C ∧ A = B ∪ C

/-- The tree that remains when the edge of `D` is cut at its upper end: the leaves of `D` are taken
out of every cluster, and the empty set is dropped. If `s` is the sibling of `D`, then `s` and `D ∪ s`
both become `s`; so these two edges merge into one. -/
def prune (T : Finset (Finset α)) (D : Finset α) : Finset (Finset α) :=
  (T.image fun B => B \ D).erase ∅

open Classical in
/-- The edges of the remaining tree that are next to the merged edge. -/
noncomputable def places (T : Finset (Finset α)) (D : Finset α) : Finset (Finset α) :=
  (prune T D).filter fun x => ∃ s, Siblings T D s ∧ Adjacent (prune T D) s x

/-- The branch `D` is glued to the middle of the edge of `x`. The clusters inside `D` come back, and
every cluster strictly above `x` gets the leaves of `D`. The cluster `x` stays, as the lower half of
its edge, and `x ∪ D` is the cluster of the upper half. -/
def glue (T : Finset (Finset α)) (D x : Finset α) : Finset (Finset α) :=
  insert (x ∪ D) (T.filter (fun B => B ⊆ D) ∪
    (prune T D).image fun B => if x ⊂ B then B ∪ D else B)

/-- The transition matrix of the branch-rotation chain, for `n ≥ 2`: cut the edge of `D`, glue `D` to
the edge of `x`. For `n ≤ 1` there is no edge to cut, and the matrix is zero. -/
noncomputable def cutAndGlue (n : ℕ) : Matrix (Cladogram n) (Cladogram n) ℝ := fun T T' =>
  ∑ D ∈ T.1.erase univ, 1 / (2 * (n : ℝ) - 2) *
    ((∑ x ∈ places T.1 D, (1 / 4 : ℝ) * (if glue T.1 D x = T'.1 then 1 else 0)) +
      (1 - ((places T.1 D).card : ℝ) / 4) * (if T = T' then 1 else 0))

-- END SHARED BLOCK

/-- **The triangulation walk is slower than `n ^ (3/2)` by a power of `n`.** There are `c > 0` and
`ε > 0` such that for all large `n` the walk on the triangulations of the polygon with `n` corners has a
relaxation time of at least `c * n ^ (3/2 + ε)`. So its relaxation time is not at most of order
`n ^ (3/2)`, and not at most of order `n ^ (3/2)` times a power of `log n` either. -/
theorem triangulation_walk_slower_by_a_power :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ (3 / 2 + ε : ℝ) ≤ relaxationTime (walk n) := by
  sorry

/-- **The branch-rotation chain is slower than `n ^ (3/2)` by a power of `n`.** There are `c > 0` and
`ε > 0` such that for all large `n` the chain on the cladograms with `n` leaves has a relaxation time of
at least `c * n ^ (3/2 + ε)`. So its relaxation time is not at most of order `n ^ (3/2)`, and not at
most of order `n ^ (3/2)` times a power of `log n` either. -/
theorem branch_rotation_chain_slower_by_a_power :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ (3 / 2 + ε : ℝ) ≤ relaxationTime (cutAndGlue n) := by
  sorry

end SlowWalksOnTriangulations
