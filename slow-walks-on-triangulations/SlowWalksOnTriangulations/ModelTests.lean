/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import SlowWalksOnTriangulations.Solution

/-!
# Tests of the definitions

Each definition is tried on small objects where the answer is known: the square, the cladogram with
three leaves in which the leaves 1 and 2 are neighbours, and matrices with one or two states. Nothing
here is part of the compared statements.
-/

set_option autoImplicit false

namespace SlowWalksOnTriangulations

open Finset

/-! ### Triangulations: the square -/

/-- The square has two diagonals. -/
example : diagonals 4 = {(0, 2), (1, 3)} := by decide +kernel

/-- A side is not a diagonal. -/
example : (0, 3) ∉ diagonals 4 := by decide +kernel

/-- The two diagonals of the square cross. -/
example : Cross (0, 2) (1, 3) := by
  unfold Cross
  decide +kernel

/-- Two diagonals with a common end do not cross. -/
example : ¬Cross (0, 2) (0, 3) := by
  unfold Cross
  decide +kernel

theorem square_one : IsTriangulation 4 {(0, 2)} where
  subset := by decide +kernel
  noncrossing := by
    unfold Cross
    decide +kernel
  maximal := by
    unfold Cross
    decide +kernel

theorem square_two : IsTriangulation 4 {(1, 3)} where
  subset := by decide +kernel
  noncrossing := by
    unfold Cross
    decide +kernel
  maximal := by
    unfold Cross
    decide +kernel

/-- The square without a diagonal is not a triangulation. -/
example : ¬IsTriangulation 4 ∅ := fun h =>
  absurd (h.maximal (0, 2) (by decide +kernel) (by simp)) (by simp)

/-- The square has one flip. -/
theorem square_flip : IsFlip (⟨{(0, 2)}, square_one⟩ : Triangulation 4) ⟨{(1, 3)}, square_two⟩ := by
  unfold IsFlip
  decide +kernel

/-- No triangulation arises from itself by a flip. -/
theorem not_isFlip_self {n : ℕ} (T : Triangulation n) : ¬IsFlip T T := fun h =>
  absurd h.1 (by simp)

/-- In the square the flip has the probability 1. -/
example : walk 4 ⟨{(0, 2)}, square_one⟩ ⟨{(1, 3)}, square_two⟩ = 1 := by
  simp only [walk, square_flip, ↓reduceIte]
  norm_num

/-- The walk never stays where it is. -/
example (n : ℕ) (T : Triangulation n) : walk n T T = 0 := by
  simp only [walk, not_isFlip_self, ↓reduceIte]

/-! ### Cladograms with two and three leaves -/

example : Nested ({0} : Finset ℕ) {0, 1} := by
  unfold Nested
  decide +kernel

example : ¬Nested ({0, 1} : Finset ℕ) {1, 2} := by
  unfold Nested
  decide +kernel

/-- The only cladogram with two leaves. -/
example : IsCladogram (univ : Finset (Fin 2)) {{0}, {1}, {0, 1}} where
  subset := by decide +kernel
  nonempty := by decide +kernel
  nested := by
    unfold Nested
    decide +kernel
  maximal := by
    unfold Nested
    decide +kernel

/-- Without the cluster of the leaf 0 the family is not maximal. -/
example : ¬IsCladogram (univ : Finset (Fin 2)) {{1}, {0, 1}} := fun h => by
  have h1 := h.maximal {0} (by decide +kernel) (by decide +kernel)
  unfold Nested at h1
  exact absurd (h1 (by decide +kernel)) (by decide +kernel)

/-- The cladogram with the leaves 0, 1, 2 in which 1 and 2 are neighbours. -/
abbrev comb : Finset (Finset (Fin 3)) := {{0}, {1}, {2}, {1, 2}, {0, 1, 2}}

example : Siblings comb {1} {2} := by
  unfold Siblings
  decide +kernel

example : ¬Siblings comb {0} {1} := by
  unfold Siblings
  decide +kernel

/-- The edge of the leaf 1 and the edge above the leaves 1 and 2 meet. -/
example : Adjacent comb {1} {1, 2} := by
  unfold Adjacent Siblings
  decide +kernel

example : ¬Adjacent comb {1} {0} := by
  unfold Adjacent Siblings
  decide +kernel

/-- Without the leaf 1 the leaves 0 and 2 are neighbours. -/
example : prune comb {1} = {{0}, {2}, {0, 2}} := by decide +kernel

/-- Cut the leaf 1 and glue it to the edge of the leaf 0. -/
example : glue comb {1} {0} = {{0}, {1}, {2}, {0, 1}, {0, 1, 2}} := by decide +kernel

/-- Glued to the edge at the root, the leaf 1 becomes the neighbour of all others. -/
example : glue comb {1} {0, 2} = {{0}, {1}, {2}, {0, 2}, {0, 1, 2}} := by decide +kernel

/-- The definition of `places`, written out. -/
theorem mem_places_iff {α : Type*} [DecidableEq α] {T : Finset (Finset α)} {D x : Finset α} :
    x ∈ places T D ↔ x ∈ prune T D ∧ ∃ s, Siblings T D s ∧ Adjacent (prune T D) s x := by
  classical
  rw [places, mem_filter]

/-- The edge of the leaf 0 is next to the place where the leaf 1 was. -/
example : ({0} : Finset (Fin 3)) ∈ places comb {1} := by
  refine mem_places_iff.2 ⟨by decide +kernel, {2}, ?_, ?_⟩
  · unfold Siblings
    decide +kernel
  · unfold Adjacent Siblings
    decide +kernel

/-- The merged edge is not next to itself. -/
example : ({2} : Finset (Fin 3)) ∉ places comb {1} := by
  refine fun h => absurd (mem_places_iff.1 h).2 ?_
  unfold Adjacent Siblings
  decide +kernel

/-! ### The relaxation time -/

/-- With one state there is no eigenvalue besides 1, and the value is 1. -/
example : relaxationTime (1 : Matrix Unit Unit ℝ) = 1 := by
  have h : {l : ℝ | ∃ f : Unit → ℝ, f ≠ 0 ∧ ∑ x, f x = 0 ∧
      (1 : Matrix Unit Unit ℝ).mulVec f = l • f} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro l ⟨f, h1, h2, -⟩
    refine h1 (funext fun x => ?_)
    cases x
    simpa using h2
  rw [relaxationTime, secondEigenvalue, h, Real.sSup_empty, sub_zero, div_one]

/-- Two states that are exchanged in every step, as for the square. -/
noncomputable def twoStates : Matrix Bool Bool ℝ :=
  fun x y => if x = y then 0 else 1

/-- For these two states `λ₂ = -1`, and the relaxation time is `1 / 2`. -/
example : relaxationTime twoStates = 1 / 2 := by
  have h : {l : ℝ | ∃ f : Bool → ℝ, f ≠ 0 ∧ ∑ x, f x = 0 ∧
      twoStates.mulVec f = l • f} = {-1} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨fun x => if x then 1 else -1, ?_, ?_, ?_⟩, ?_⟩
    · intro h
      simpa using congrFun h true
    · simp
    · funext x
      cases x <;> simp [twoStates, Matrix.mulVec, dotProduct]
    · rintro l ⟨f, h1, h2, h3⟩
      have h4 : f true + f false = 0 := by simpa using h2
      have h5 : f false = l * f true := by
        simpa [twoStates, Matrix.mulVec, dotProduct] using congrFun h3 true
      have h6 : f true ≠ 0 := fun h => h1 (funext fun x => by
        cases x
        · simpa [h] using h4
        · exact h)
      have h7 : (l + 1) * f true = 0 := by linarith
      linarith [(mul_eq_zero.1 h7).resolve_right h6]
  rw [relaxationTime, secondEigenvalue, h, csSup_singleton]
  norm_num

end SlowWalksOnTriangulations
