import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Mul
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The flip walk on the triangulations of a polygon: the statement

A triangulation of a convex polygon with `n` corners is a maximal set of diagonals no two of which
cross. One step of the walk picks one of its `n - 3` diagonals, each with the same chance, takes it
out, and puts in the other diagonal of the quadrilateral that is left.

David Aldous ("Mixing Times for the Branch-Rotation Chain on Cladograms (or the Triangulation Walk)",
item 4 of "Some Open Problems", May 2003) describes two chains, this one and one on cladograms, and
writes: "For each chain, show that the relaxation time is at most order `n ^ (3/2)`." The relaxation
time is `1 / (1 - λ₂)`. This file is about the triangulations only; the chain on cladograms is in
`CladoStatement`.

There are two statements. `SlowerThanThreeHalves`: the relaxation time is at least a constant times
`n ^ (3/2) * log n`. `SlowerByAPower`: it is at least a constant times `n ^ (3/2 + ε)`, for some
`ε > 0`; this is stronger. By each of them the upper bound asked for does not hold for this walk.

This file has only the definitions and the statements, no proofs of them. The file `Main` is about
the first statement. For the second one there is no complete Lean proof in these files: `Power`
derives it from the statement `ProfilesExist`, which is not proved here.
-/

set_option autoImplicit false

namespace GroupApproximation.FlipWalk

open Finset Filter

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

instance finite_triangulation (n : ℕ) : Finite (Triangulation n) :=
  Finite.of_injective
    (fun T : Triangulation n => (⟨T.1, mem_powerset.2 T.2.subset⟩ : (diagonals n).powerset))
    fun _ _ h => Subtype.ext (congrArg (fun S => S.1) h)

noncomputable instance fintype_triangulation (n : ℕ) : Fintype (Triangulation n) :=
  Fintype.ofFinite _

open Classical in
/-- The transition matrix of the flip walk. Each flip has the probability `1 / (n - 3)`. (A
triangulation has `n - 3` diagonals and each of them has exactly one flip, so the rows have the
sum 1; this is proved as `walk_row_sum`.) -/
noncomputable def walk (n : ℕ) : Matrix (Triangulation n) (Triangulation n) ℝ :=
  fun T T' => if IsFlip T T' then 1 / ((n : ℝ) - 3) else 0

/-- The second largest eigenvalue `λ₂` of a symmetric matrix with row sums 1. The constants are an
eigenvector for the eigenvalue 1; `λ₂` is the largest eigenvalue that has an eigenvector orthogonal
to the constants. -/
noncomputable def secondEigenvalue {α : Type*} [Fintype α] (P : Matrix α α ℝ) : ℝ :=
  sSup {l : ℝ | ∃ f : α → ℝ, f ≠ 0 ∧ ∑ x, f x = 0 ∧ P.mulVec f = l • f}

/-- The relaxation time `1 / (1 - λ₂)`. -/
noncomputable def relaxationTime {α : Type*} [Fintype α] (P : Matrix α α ℝ) : ℝ :=
  1 / (1 - secondEigenvalue P)

/-- For all large `n` the flip walk on the triangulations of the polygon with `n` corners has a
relaxation time of at least `c * n ^ (3/2) * log n`. -/
def SlowerThanThreeHalves : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    c * (n : ℝ) ^ (3 / 2 : ℝ) * Real.log n ≤ relaxationTime (walk n)

/-- There are `c > 0` and `ε > 0` such that for all large `n` the flip walk on the triangulations of
the polygon with `n` corners has a relaxation time of at least `c * n ^ (3/2 + ε)`. -/
def SlowerByAPower : Prop :=
  ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
    c * (n : ℝ) ^ (3 / 2 + ε : ℝ) ≤ relaxationTime (walk n)

/-- The upper bound that the problem asks for, for this walk: the relaxation time is at most of order
`n ^ (3/2)`. -/
def AtMostThreeHalves : Prop :=
  ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, relaxationTime (walk n) ≤ C * (n : ℝ) ^ (3 / 2 : ℝ)

end GroupApproximation.FlipWalk
