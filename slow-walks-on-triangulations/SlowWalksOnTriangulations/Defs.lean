/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The two walks and their relaxation times: the definitions

These are the definitions of `Challenge.lean`, without a change.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `SlowWalksOnTriangulations/Challenge.lean` and `SlowWalksOnTriangulations/Solution.lean`)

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

end SlowWalksOnTriangulations
