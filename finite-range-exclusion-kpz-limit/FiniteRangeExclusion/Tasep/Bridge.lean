/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Challenge
public import FiniteRangeExclusion.Tasep.AiryKernel

/-!
# The kernels of the statement as contour integrals

`airy x = S 1 0 x` and `sKernel t x v u = S t x (u - v)`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Complex
open scoped Real

namespace FiniteRangeExclusion.Airy

theorem airy_eq_S (x : ℝ) : FiniteRangeExclusion.airy x = S 1 0 x := by
  rw [S_eq (η := 1) zero_le_one (Or.inl one_pos) (by norm_num)]
  unfold FiniteRangeExclusion.airy lineInt
  rw [← integral_neg_eq_self (integrand 1 0 x 1)]
  have key : ∀ s : ℝ, Complex.exp (Complex.I * (((s : ℂ) + Complex.I) ^ 3 / 3 +
      (x : ℂ) * ((s : ℂ) + Complex.I))) = integrand 1 0 x 1 (-s) := by
    intro s
    unfold integrand phase
    congr 1
    push_cast
    linear_combination ((s : ℂ) ^ 3 * I / 3 + (s : ℂ) * I + (I ^ 2 - 1) / 3 + (x : ℂ)) * I_sq
  simp only [key]

/-- The change of variables `w = l v - x / t` with `l = t^(-1/3)`. -/
theorem S_eq_airy {t : ℝ} (ht : 0 < t) (x z : ℝ) :
    S t x z = t ^ (-(1 / 3 : ℝ)) * Real.exp (2 * x ^ 3 / (3 * t ^ 2) + z * x / t)
      * S 1 0 (z * t ^ (-(1 / 3 : ℝ)) + x ^ 2 * t ^ (-(4 / 3 : ℝ))) := by
  set l : ℝ := t ^ (-(1 / 3 : ℝ)) with hl
  have hl0 : 0 < l := Real.rpow_pos_of_pos ht _
  have hl3 : l ^ 3 = t⁻¹ := by
    rw [hl, ← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_neg_one]
    norm_num
  have hl4 : t ^ (-(4 / 3 : ℝ)) = l ^ 4 := by
    rw [hl, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    norm_num
  have htl : t = (l ^ 3)⁻¹ := by rw [hl3, inv_inv]
  have hη : 0 < t * (l - x * l ^ 3) + x := by
    have e : t * (l - x * l ^ 3) + x = t * l := by
      rw [hl3]
      field_simp
      ring
    rw [e]
    exact mul_pos ht hl0
  rw [S_eq (η := l - x * l ^ 3) ht.le (Or.inl ht) hη,
    S_eq (t := 1) (x := 0) (η := 1) zero_le_one (Or.inl one_pos) (by norm_num), hl4]
  set Y : ℝ := z * l + x ^ 2 * l ^ 4 with hY
  set C : ℝ := 2 * x ^ 3 / (3 * t ^ 2) + z * x / t with hC
  have hpt : ∀ s : ℝ, integrand t x z (l - x * l ^ 3) (l * s)
      = (Real.exp C : ℂ) * integrand 1 0 Y 1 s := by
    intro s
    unfold integrand phase
    rw [ofReal_exp, ← Complex.exp_add]
    congr 1
    have hl0' : (l : ℂ) ≠ 0 := ofReal_ne_zero.2 hl0.ne'
    have htc : (t : ℂ) = ((l : ℂ) ^ 3)⁻¹ := by exact_mod_cast htl
    rw [hC, hY]
    push_cast
    rw [htc]
    field_simp
    ring
  have hcv : lineInt t x z (l - x * l ^ 3) = (l * Real.exp C : ℝ) * lineInt 1 0 Y 1 := by
    have h := Measure.integral_comp_mul_left (integrand t x z (l - x * l ^ 3)) l
    simp only [hpt] at h
    rw [integral_const_mul, abs_inv, abs_of_pos hl0, real_smul, ofReal_inv] at h
    unfold lineInt
    have hl0' : (l : ℂ) ≠ 0 := ofReal_ne_zero.2 hl0.ne'
    rw [ofReal_mul, mul_assoc, h, mul_inv_cancel_left₀ hl0']
  rw [hcv, re_ofReal_mul]
  ring

theorem sKernel_eq_S {t : ℝ} (ht : 0 < t) (x v u : ℝ) :
    FiniteRangeExclusion.sKernel t x v u = S t x (u - v) := by
  rw [S_eq_airy ht, FiniteRangeExclusion.sKernel, airy_eq_S]
  congr 2
  · congr 2
    ring
  · ring

end FiniteRangeExclusion.Airy
