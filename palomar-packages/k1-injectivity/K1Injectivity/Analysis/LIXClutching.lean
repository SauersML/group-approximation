/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-! # The clutching layer for STW Problem LIX -/

@[expose] public section

namespace K1Injectivity
namespace LIX

open scoped Matrix

set_option linter.unusedSectionVars false

noncomputable section

section Obstruction

variable {X : Type*} [TopologicalSpace X] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {n : Type*} [Fintype n] [DecidableEq n]

open scoped ComplexOrder in
/-- A partial isometry absorbs its initial projection. -/
theorem mul_source_of_partialIsometry {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W q : Matrix ι ι ℂ} (hq : Wᴴ * W = q) (hidem : q * q = q) : W * q = W := by
  have hqs : qᴴ = q := by
    rw [← hq, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hzero : (W * q - W)ᴴ * (W * q - W) = 0 := by
    have e : (W * q - W)ᴴ * (W * q - W)
        = q * (Wᴴ * W) * q - q * (Wᴴ * W) - Wᴴ * W * q + Wᴴ * W := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hqs]
      noncomm_ring
    rw [e, hq]
    simp only [hidem]
    noncomm_ring
  have h := Matrix.conjTranspose_mul_self_eq_zero.mp hzero
  exact sub_eq_zero.mp h

end Obstruction

end

end LIX
end K1Injectivity
