/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.AiryKernel

/-!
# Cubic decay of the Airy kernel at hitting times

At a hitting time `τ` of a barrier of linear growth the value `S t (x - τ) U` has `U` bounded below
linearly in `τ`, and then it is smaller than `exp (-τ³ / (3 t²))`, uniformly.
-/

@[expose] public section

set_option autoImplicit false

open scoped Real

namespace FiniteRangeExclusion.Tasep

open Airy

theorem exists_abs_S_le_cubic {t : ℝ} (ht : 0 < t) (x : ℝ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ U : ℝ, 0 ≤ τ → -(A * (1 + τ)) ≤ U →
      |S t (x - τ) U| ≤ C * Real.exp (-(τ ^ 3 / (3 * t ^ 2))) := by
  set k : ℝ := x + |x| + 1 with hk
  have hk1 : 1 ≤ k := by
    have := neg_abs_le x
    linarith
  set K : ℝ := k / t ^ 2 + A / t with hK
  have hK0 : 0 ≤ K := by
    have : 0 ≤ k := zero_le_one.trans hk1
    positivity
  refine ⟨Real.exp (9 * K ^ 3 * t ^ 4) * Real.sqrt π / (2 * π), by positivity,
    fun τ U hτ hU => ?_⟩
  set m : ℝ := |x| + 1 + τ with hm
  have hm0 : 0 ≤ m := by positivity
  set η : ℝ := m / t with hη
  have hη0 : 0 ≤ η := div_nonneg hm0 ht.le
  have htη : t * η + (x - τ) = k := by
    rw [hη, mul_div_cancel₀ _ ht.ne', hm, hk]
    ring
  have hpos : 0 < t * η + (x - τ) := by
    rw [htη]
    linarith
  refine (abs_S_le ht.le (Or.inl ht) hpos).trans ?_
  rw [htη]
  have hsq : Real.sqrt (π / k) ≤ Real.sqrt π :=
    Real.sqrt_le_sqrt (div_le_self Real.pi_pos.le hk1)
  have hexp : t * η ^ 3 / 3 + (x - τ) * η ^ 2 - U * η
      ≤ 9 * K ^ 3 * t ^ 4 + -(τ ^ 3 / (3 * t ^ 2)) := by
    have hx : x - τ = k - m := by
      rw [hk, hm]
      ring
    have h1 : t * η ^ 3 / 3 + (x - τ) * η ^ 2 = -(2 * m ^ 3 / (3 * t ^ 2)) + k * m ^ 2 / t ^ 2 := by
      rw [hx, hη]
      field_simp
      ring
    have h2 : -(U * η) ≤ A * m ^ 2 / t := by
      have h3 : -(A * m) ≤ U := by
        refine le_trans (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hA)) hU
        have := abs_nonneg x
        linarith
      have h4 := mul_le_mul_of_nonneg_right (neg_le.1 h3) hη0
      rw [neg_mul] at h4
      refine h4.trans_eq ?_
      rw [hη]
      ring
    have h5 : k * m ^ 2 / t ^ 2 + A * m ^ 2 / t = K * m ^ 2 := by
      rw [hK]
      ring
    have h6 : K * m ^ 2 - m ^ 3 / (3 * t ^ 2) ≤ 9 * K ^ 3 * t ^ 4 := by
      rcases le_or_gt (3 * K * t ^ 2) m with h | h
      · have h7 : K * m ^ 2 ≤ m ^ 3 / (3 * t ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          have := mul_le_mul_of_nonneg_right h (sq_nonneg m)
          nlinarith
        have : 0 ≤ 9 * K ^ 3 * t ^ 4 := by positivity
        linarith
      · have h7 : K * m ^ 2 ≤ K * (3 * K * t ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm0 h.le 2) hK0
        have h8 : 0 ≤ m ^ 3 / (3 * t ^ 2) := by positivity
        have e : K * (3 * K * t ^ 2) ^ 2 = 9 * K ^ 3 * t ^ 4 := by ring
        linarith
    have h9 : τ ^ 3 / (3 * t ^ 2) ≤ m ^ 3 / (3 * t ^ 2) := by
      refine div_le_div_of_nonneg_right (pow_le_pow_left₀ hτ ?_ 3) (by positivity)
      have := abs_nonneg x
      linarith
    have e : 2 * m ^ 3 / (3 * t ^ 2) = m ^ 3 / (3 * t ^ 2) + m ^ 3 / (3 * t ^ 2) := by ring
    linarith
  rw [div_mul_eq_mul_div, mul_right_comm (Real.exp (9 * K ^ 3 * t ^ 4)), ← Real.exp_add]
  exact div_le_div_of_nonneg_right (mul_le_mul (Real.exp_le_exp.2 hexp) hsq (Real.sqrt_nonneg _)
    (Real.exp_nonneg _)) (by positivity)

end FiniteRangeExclusion.Tasep
