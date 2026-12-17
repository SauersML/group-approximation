/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Quadratic transport under a contraction
-/

@[expose] public section

namespace GroupApproximation

namespace HilbertQuadraticTransport

universe u v

variable {E : Type u} {F : Type v}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Absolute form of quadratic transport, with the right-hand side measured
at the source vector. -/
theorem abs_norm_apply_sq_sub_le_of_norm_le_one_of_norm_sub_le
    (T : E →L[ℂ] F) (x y : E) (epsilon : ℝ)
    (hT : ‖T‖ ≤ 1) (hepsilon : 0 ≤ epsilon)
    (hxy : ‖y - x‖ ≤ epsilon) :
    |‖T y‖ ^ 2 - ‖T x‖ ^ 2| ≤
      2 * epsilon * ‖T x‖ + epsilon ^ 2 := by
  have hdiffApply : ‖T (y - x)‖ ≤ epsilon := by
    calc
      ‖T (y - x)‖ ≤ ‖T‖ * ‖y - x‖ := T.le_opNorm (y - x)
      _ ≤ 1 * epsilon :=
        mul_le_mul hT hxy (norm_nonneg _) (by norm_num)
      _ = epsilon := one_mul epsilon
  have hnormDiff : |‖T y‖ - ‖T x‖| ≤ epsilon := by
    calc
      |‖T y‖ - ‖T x‖| ≤ ‖T y - T x‖ := abs_norm_sub_norm_le _ _
      _ = ‖T (y - x)‖ := by rw [map_sub]
      _ ≤ epsilon := hdiffApply
  rw [abs_le] at hnormDiff ⊢
  rcases le_total ‖T y‖ ‖T x‖ with hyx | hxyNorm
  · constructor <;>
      nlinarith [hepsilon, norm_nonneg (T x), norm_nonneg (T y)]
  · constructor <;>
      nlinarith [hepsilon, norm_nonneg (T x), norm_nonneg (T y)]

end HilbertQuadraticTransport

end GroupApproximation
