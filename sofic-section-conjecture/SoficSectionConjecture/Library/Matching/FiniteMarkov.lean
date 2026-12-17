/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SoficSectionConjecture.Library.Matching.BlockIndex

/-!
# Finite Markov bounds
-/

@[expose] public section

namespace GroupApproximation

open scoped BigOperators

variable {Y : FiniteModel}

/-- Finite Markov inequality, with real-valued weights. -/
theorem threshold_mul_card_le_sum (f : Y → ℝ) (hf : ∀ x, 0 ≤ f x)
    {η : ℝ} (_hη : 0 ≤ η) :
    η * ((Finset.univ.filter fun x ↦ η < f x).card : ℝ) ≤ ∑ x, f x := by
  calc
    η * ((Finset.univ.filter fun x ↦ η < f x).card : ℝ) =
        (Finset.univ.filter fun x ↦ η < f x).sum (fun _ ↦ η) := by
      simp [mul_comm]
    _ ≤ (Finset.univ.filter fun x ↦ η < f x).sum f := by
      apply Finset.sum_le_sum
      intro x hx
      exact (Finset.mem_filter.mp hx).2.le
    _ ≤ ∑ x, f x := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ ↦ hf _)

end GroupApproximation
