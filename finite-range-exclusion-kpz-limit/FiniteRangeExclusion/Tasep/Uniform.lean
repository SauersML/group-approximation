/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.Steep

/-!
# Uniform bounds for the kernel

A Gaussian bound for the circle integral, and an elementary cubic bound for the exponent,
valid for every radius `1 - x` with `0 ≤ x ≤ 1/2`.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Complex
open scoped Topology Real

namespace FiniteRangeExclusion.Tasep

/-- The Gaussian integral over one period. -/
theorem integral_exp_cos_le {r G : ℝ} (hr : 1 / 2 ≤ r) (hG : 0 < G) :
    ∫ θ in (-π)..π, Real.exp (-(r * (1 - Real.cos θ) * G))
      ≤ Real.sqrt (π / (G / π ^ 2)) := by
  have hb : 0 < G / π ^ 2 := div_pos hG (pow_pos Real.pi_pos 2)
  have hi := integrable_exp_neg_mul_sq hb
  have hπ : -π ≤ π := by linarith [Real.pi_pos]
  rw [← integral_gaussian, intervalIntegral.integral_of_le hπ]
  refine le_trans ?_ (setIntegral_le_integral (s := Set.Ioc (-π) π) hi
    (ae_of_all _ fun _ => (Real.exp_pos _).le))
  refine setIntegral_mono_on ?_ hi.integrableOn measurableSet_Ioc fun θ hθ => ?_
  · exact (by fun_prop : Continuous fun θ : ℝ =>
      Real.exp (-(r * (1 - Real.cos θ) * G))).integrableOn_Ioc
  have habs : |θ| ≤ π := abs_le.2 ⟨hθ.1.le, hθ.2⟩
  have hcos := Real.cos_le_one_sub_mul_cos_sq habs
  have h1 : 2 / π ^ 2 * θ ^ 2 ≤ 1 - Real.cos θ := by linarith
  refine Real.exp_le_exp.2 ?_
  rw [neg_mul]
  refine neg_le_neg ?_
  have h2 : 1 / 2 * (2 / π ^ 2 * θ ^ 2) * G ≤ r * (1 - Real.cos θ) * G :=
    mul_le_mul_of_nonneg_right (mul_le_mul hr h1 (by positivity) (by linarith)) hG.le
  refine le_trans (le_of_eq ?_) h2
  ring

/-- **Gaussian bound.** -/
theorem norm_core_le_sqrt (p : ℕ) (q : ℤ) {t r : ℝ} (hr : 1 / 2 ≤ r) (hr2 : r < 2)
    (hG : 0 < t / 2 - 2 * p / (2 - r) ^ 2) :
    ‖core p q t r‖ ≤ (2 - r) ^ p * r ^ q * Real.exp (t * (r - 1) / 2)
      * (Real.sqrt (π / ((t / 2 - 2 * p / (2 - r) ^ 2) / π ^ 2)) / (2 * π)) := by
  have hr0 : 0 < r := by linarith
  set G := t / 2 - 2 * p / (2 - r) ^ 2 with hGd
  set V := (2 - r) ^ p * r ^ q * Real.exp (t * (r - 1) / 2) with hV
  have hV0 : 0 ≤ V := by
    have : 0 ≤ 2 - r := by linarith
    positivity
  have h := core_div_eq p q t r one_pos
  simp only [Complex.ofReal_one, inv_one, one_mul, div_one] at h
  have hπ : -π ≤ π := by linarith [Real.pi_pos]
  rw [h, ← intervalIntegral.integral_of_le hπ, norm_mul]
  have h3 : ‖(2 * π : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  have h4 : ‖∫ θ in (-π)..π, coreFun p q t r θ‖
      ≤ ∫ θ in (-π)..π, V * Real.exp (-(r * (1 - Real.cos θ) * G)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hπ (ae_of_all _ fun θ _ => ?_) ?_
    · exact norm_coreFun_le p q hr0 hr2 θ
    · exact (by fun_prop : Continuous fun θ : ℝ =>
        V * Real.exp (-(r * (1 - Real.cos θ) * G))).intervalIntegrable _ _
  rw [h3]
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans ?_
  rw [intervalIntegral.integral_const_mul]
  have h5 := integral_exp_cos_le hr hG
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hV0)
    (by positivity)).trans (le_of_eq ?_)
  ring

/-- `log (1 + x) ≤ x - x²/2 + x³/3`. -/
theorem log_one_add_le_cubic {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  set f : ℝ → ℝ := fun y => y - y ^ 2 / 2 + y ^ 3 / 3 - Real.log (1 + y) with hf
  have hd : ∀ y : ℝ, 0 ≤ y → HasDerivAt f (y ^ 3 / (1 + y)) y := by
    intro y hy
    have h1 : (1 + y) ≠ 0 := by positivity
    have h := (((hasDerivAt_id y).sub ((hasDerivAt_pow 2 y).div_const 2)).add
      ((hasDerivAt_pow 3 y).div_const 3)).sub (((hasDerivAt_id y).const_add 1).log h1)
    refine h.congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have hm : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (f' := fun y => y ^ 3 / (1 + y)) (fun y hy => ?_) (fun y hy => ?_)
    · rw [interior_Ici] at hy
      exact (hd y (le_of_lt hy)).hasDerivWithinAt
    · rw [interior_Ici] at hy
      have : (0 : ℝ) < y := hy
      positivity
  have h := hm Set.self_mem_Ici hx hx
  have h0 : f 0 = 0 := by simp [hf]
  rw [h0] at h
  exact sub_nonneg.1 h

/-- `-log (1 - x) ≤ x + x²/2 + x³/3 + x⁴/2` for `x ≤ 1/2`. -/
theorem neg_log_one_sub_le_quartic {x : ℝ} (hx : 0 ≤ x) (hx2 : x ≤ 1 / 2) :
    -Real.log (1 - x) ≤ x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / 2 := by
  set f : ℝ → ℝ := fun y => y + y ^ 2 / 2 + y ^ 3 / 3 + y ^ 4 / 2 + Real.log (1 - y) with hf
  have hd : ∀ y : ℝ, y ≤ 1 / 2 → HasDerivAt f (y ^ 3 * (1 - 2 * y) / (1 - y)) y := by
    intro y hy
    have h1 : (1 - y) ≠ 0 := by
      have : 0 < 1 - y := by linarith
      positivity
    have h := ((((hasDerivAt_id y).add ((hasDerivAt_pow 2 y).div_const 2)).add
      ((hasDerivAt_pow 3 y).div_const 3)).add ((hasDerivAt_pow 4 y).div_const 2)).add
      (((hasDerivAt_id y).const_sub 1).log h1)
    refine h.congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have hm : MonotoneOn f (Set.Icc 0 (1 / 2)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 2))
      (fun y hy => (hd y hy.2).continuousAt.continuousWithinAt)
      (f' := fun y => y ^ 3 * (1 - 2 * y) / (1 - y)) (fun y hy => ?_) (fun y hy => ?_)
    · rw [interior_Icc] at hy
      exact (hd y hy.2.le).hasDerivWithinAt
    · rw [interior_Icc] at hy
      have h1 : 0 < y := hy.1
      have h2 : 0 ≤ 1 - 2 * y := by linarith [hy.2]
      have h3 : 0 < 1 - y := by linarith [hy.2]
      positivity
  have h := hm (Set.left_mem_Icc.2 (by norm_num)) ⟨hx, hx2⟩ hx
  have h0 : f 0 = 0 := by simp [hf]
  rw [h0] at h
  simp only [hf] at h
  linarith

/-- **The cubic bound for the value at the saddle.** -/
theorem value_le_exp (p k : ℕ) (t : ℝ) {x : ℝ} (hx : 0 ≤ x) (hx2 : x ≤ 1 / 2) :
    (1 + x) ^ p * (1 - x) ^ (-(k : ℤ)) * Real.exp (-(t * x) / 2)
      ≤ Real.exp (-x * (t / 2 - p - k) - x ^ 2 * ((p : ℝ) - k) / 2
          + x ^ 3 * ((p : ℝ) + k) / 3 + k * x ^ 4 / 2) := by
  have h1 : 0 < 1 + x := by linarith
  have h2 : 0 < 1 - x := by linarith
  have e1 : (1 + x) ^ p = Real.exp (p * Real.log (1 + x)) := by
    rw [Real.exp_nat_mul, Real.exp_log h1]
  have e2 : (1 - x) ^ (-(k : ℤ)) = Real.exp (k * -Real.log (1 - x)) := by
    rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log h2, zpow_neg, zpow_natCast, inv_pow]
  rw [e1, e2, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h3 := mul_le_mul_of_nonneg_left (log_one_add_le_cubic hx) (Nat.cast_nonneg (α := ℝ) p)
  have h4 := mul_le_mul_of_nonneg_left (neg_log_one_sub_le_quartic hx hx2)
    (Nat.cast_nonneg (α := ℝ) k)
  have e3 : -x * (t / 2 - p - k) - x ^ 2 * ((p : ℝ) - k) / 2 + x ^ 3 * ((p : ℝ) + k) / 3
      + k * x ^ 4 / 2
      = p * (x - x ^ 2 / 2 + x ^ 3 / 3) + k * (x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / 2)
        + -(t * x) / 2 := by ring
  rw [e3]
  linarith

/-- **The uniform bound.** With radius `1 - x` and a gap of order `δ⁻²`, the rescaled
integral is bounded by the value at the saddle. -/
theorem inv_mul_norm_core_le (p k : ℕ) {t x δ g : ℝ} (hx : 0 ≤ x) (hx2 : x ≤ 1 / 2)
    (hδ : 0 < δ) (hg : 0 < g) (hG : g ≤ δ ^ 2 * (t / 2 - 2 * p / (1 + x) ^ 2)) :
    δ⁻¹ * ‖core p (-(k : ℤ)) t (1 - x)‖
      ≤ Real.sqrt (π / g) / 2 * Real.exp (-x * (t / 2 - p - k) - x ^ 2 * ((p : ℝ) - k) / 2
          + x ^ 3 * ((p : ℝ) + k) / 3 + k * x ^ 4 / 2) := by
  set G := t / 2 - 2 * p / (1 + x) ^ 2 with hGd
  have hG0 : 0 < G := pos_of_mul_pos_right (hg.trans_le hG) (sq_nonneg δ)
  have e1 : 2 - (1 - x) = 1 + x := by ring
  have h := norm_core_le_sqrt p (-(k : ℤ)) (t := t) (r := 1 - x) (by linarith) (by linarith)
    (by rwa [e1])
  rw [e1, ← hGd] at h
  have e2 : t * (1 - x - 1) / 2 = -(t * x) / 2 := by ring
  rw [e2] at h
  have h3 := value_le_exp p k t hx hx2
  have h4 : Real.sqrt (π / (G / π ^ 2)) / (2 * π) ≤ δ * (Real.sqrt (π / g) / 2) := by
    have e3 : Real.sqrt (π / (G / π ^ 2)) = π * Real.sqrt (π / G) := by
      have : π / (G / π ^ 2) = π ^ 2 * (π / G) := by
        field_simp
      rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq Real.pi_pos.le]
    have e4 : π * Real.sqrt (π / G) / (2 * π) = Real.sqrt (π / G) / 2 := by
      field_simp
    have e5 : δ * Real.sqrt (π / g) = Real.sqrt (π / (g / δ ^ 2)) := by
      have : π / (g / δ ^ 2) = δ ^ 2 * (π / g) := by
        field_simp
      rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hδ.le]
    rw [e3, e4, ← mul_div_assoc, e5]
    refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) (by norm_num)
    refine div_le_div_of_nonneg_left Real.pi_pos.le (div_pos hg (pow_pos hδ 2)) ?_
    rw [div_le_iff₀ (pow_pos hδ 2), mul_comm]
    exact hG
  have h5 := h.trans (mul_le_mul h3 h4 (by positivity) (Real.exp_nonneg _))
  rw [inv_mul_le_iff₀ hδ]
  exact h5.trans_eq (by ring)

end FiniteRangeExclusion.Tasep
