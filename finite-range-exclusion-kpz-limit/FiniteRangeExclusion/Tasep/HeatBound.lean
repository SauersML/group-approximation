/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.LocalCLT

/-!
# A tilted local bound for the negative binomial probabilities

Uniform exponential bounds for `choose (d - 1) j * 2^(-d)`, which dominate the transition
part of the kernel.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Complex
open scoped Topology Real

namespace FiniteRangeExclusion.Tasep

/-- Cauchy's formula for the coefficients of `(r z / (1 - r z))^(j + 1)`. -/
theorem integral_negBinomial {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (j d : ℕ) (hd : 1 ≤ d) :
    ∫ θ in (-π)..π, (r * cexp (θ * I) / (1 - r * cexp (θ * I))) ^ (j + 1) * cexp (-(d * θ * I))
      = 2 * π * (((d - 1).choose j : ℂ) * (r : ℂ) ^ d) := by
  set F : ℕ → ℝ → ℂ := fun n θ => (((n + j).choose j : ℂ) * (r : ℂ) ^ (n + j + 1))
    * cexp (((n + j + 1 : ℕ) - (d : ℕ) : ℤ) * I * θ) with hF
  set b : ℕ → ℝ := fun n => ((n + j).choose j : ℝ) * r ^ (n + j + 1) with hb
  have hr1 : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg h0.le]
  have hbs : Summable b := by
    have h := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) j hr1).summable
    refine (h.mul_right (r ^ (j + 1))).congr fun n => ?_
    simp only [hb]
    ring
  have hnorm : ∀ n θ, ‖F n θ‖ = b n := by
    intro n θ
    have e : (((n + j + 1 : ℕ) - (d : ℕ) : ℤ) : ℂ) * I * θ
        = ((((n + j + 1 : ℕ) - (d : ℕ) : ℤ) * θ : ℝ) : ℂ) * I := by
      push_cast
      ring
    simp only [hF, hb]
    rw [norm_mul, e, Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul, norm_pow,
      Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg h0.le]
  have hsum : ∀ θ : ℝ, HasSum (fun n => F n θ)
      ((r * cexp (θ * I) / (1 - r * cexp (θ * I))) ^ (j + 1) * cexp (-(d * θ * I))) := by
    intro θ
    set z : ℂ := r * cexp (θ * I) with hz
    have hz1 : ‖z‖ < 1 := by
      rw [hz, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
      exact hr1
    have h := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℂ) j hz1).mul_left
      (z ^ (j + 1) * cexp (-(d * θ * I)))
    have e1 : z ^ (j + 1) * cexp (-(d * θ * I)) * (1 / (1 - z) ^ (j + 1))
        = (z / (1 - z)) ^ (j + 1) * cexp (-(d * θ * I)) := by
      rw [div_pow]
      ring
    rw [e1] at h
    refine h.congr_fun fun n => ?_
    have e2 : cexp (((n + j + 1 : ℕ) - (d : ℕ) : ℤ) * I * θ)
        = cexp (θ * I) ^ (n + j + 1) * cexp (-(d * θ * I)) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp only [hF]
    rw [e2, hz, mul_pow, mul_pow]
    ring
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := -π) (b := π) (F := F)
    (f := fun θ => (r * cexp (θ * I) / (1 - r * cexp (θ * I))) ^ (j + 1) * cexp (-(d * θ * I)))
    (fun n _ => b n)
    (fun n => (by fun_prop : Continuous (F n)).aestronglyMeasurable)
    (fun n => ae_of_all _ fun θ _ => (hnorm n θ).le)
    (ae_of_all _ fun _ _ => hbs) intervalIntegrable_const
    (ae_of_all _ fun θ _ => hsum θ)
  rw [← h.tsum_eq]
  have hI : ∀ n, ∫ θ in (-π)..π, F n θ
      = (((n + j).choose j : ℂ) * (r : ℂ) ^ (n + j + 1))
        * (if ((n + j + 1 : ℕ) - (d : ℕ) : ℤ) = 0 then (2 * π : ℂ) else 0) := by
    intro n
    simp only [hF]
    rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
  simp only [hI]
  by_cases hjd : j + 1 ≤ d
  · rw [tsum_eq_single (d - (j + 1))]
    · have e1 : d - (j + 1) + j = d - 1 := by omega
      have e2 : d - 1 + 1 = d := by omega
      rw [e1, e2, if_pos (by omega)]
      ring
    · intro n hn
      rw [if_neg (by omega), mul_zero]
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, mul_zero]
    have : ∀ n : ℕ, ((n + j + 1 : ℕ) - (d : ℕ) : ℤ) ≠ 0 := fun n => by omega
    simp only [if_neg (this _), mul_zero, tsum_zero]

set_option maxHeartbeats 1600000 in
theorem choose_mul_pow_le {r : ℝ} (h0 : 1 / 3 ≤ r) (h1 : r ≤ 2 / 3) (j d : ℕ) (hd : 1 ≤ d) :
    ((d - 1).choose j : ℝ) * r ^ d
      ≤ (r / (1 - r)) ^ (j + 1) * (5 / Real.sqrt (j + 1)) := by
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  have h1r : 0 < 1 - r := by linarith
  have hj : (0 : ℝ) < j + 1 := by positivity
  set B : ℝ := (j + 1) / (20 * π ^ 2) with hB
  have hB0 : 0 < B := div_pos hj (by positivity)
  set V : ℝ := (r / (1 - r)) ^ (j + 1) with hV
  have hV0 : 0 ≤ V := pow_nonneg (div_nonneg hr0.le h1r.le) _
  have hbound : ∀ θ : ℝ, |θ| ≤ π →
      ‖(r * cexp (θ * I) / (1 - r * cexp (θ * I))) ^ (j + 1) * cexp (-(d * θ * I))‖
        ≤ V * Real.exp (-B * θ ^ 2) := by
    intro θ hθ
    have e0 : -((d : ℂ) * θ * I) = ((-(d * θ) : ℝ) : ℂ) * I := by
      push_cast
      ring
    have hsq : ‖1 - r * cexp (θ * I)‖ ^ 2 = (1 - r) ^ 2 + 2 * r * (1 - Real.cos θ) := by
      have a1 : (cexp (θ * I)).re = Real.cos θ := Complex.exp_ofReal_mul_I_re θ
      have a2 : (cexp (θ * I)).im = Real.sin θ := Complex.exp_ofReal_mul_I_im θ
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul, a1, a2]
      linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
    have hc := Real.cos_le_one θ
    have hc1 := Real.neg_one_le_cos θ
    have hpos : 0 < ‖1 - r * cexp (θ * I)‖ ^ 2 := by
      rw [hsq]
      have : 0 ≤ 2 * r * (1 - Real.cos θ) := mul_nonneg (by linarith) (by linarith)
      have := pow_pos h1r 2
      linarith
    have hne : 0 < ‖1 - r * cexp (θ * I)‖ :=
      lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by rwa [zero_pow two_ne_zero])
    set x : ℝ := 2 * r * (1 - Real.cos θ) / (1 - r) ^ 2 with hx
    have hx0 : 0 ≤ x := div_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
    have h19 : 1 / 9 ≤ (1 - r) ^ 2 := by nlinarith
    have hx24 : x ≤ 24 := by
      rw [hx, div_le_iff₀ (pow_pos h1r 2)]
      have : 2 * r * (1 - Real.cos θ) ≤ 2 * (2 / 3) * 2 :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
      linarith
    have hxθ : 3 * θ ^ 2 / π ^ 2 ≤ x := by
      have h2 := Real.cos_le_one_sub_mul_cos_sq hθ
      have h3 : 2 / π ^ 2 * θ ^ 2 ≤ 1 - Real.cos θ := by linarith
      have h4 : 3 / 2 * (1 - r) ^ 2 ≤ 2 * r := by nlinarith
      rw [hx, le_div_iff₀ (pow_pos h1r 2)]
      have h5 := mul_le_mul h4 h3 (by positivity) (by linarith : (0 : ℝ) ≤ 2 * r)
      refine le_trans (le_of_eq ?_) h5
      ring
    have hratio : ((1 - r) / ‖1 - r * cexp (θ * I)‖) ^ 2 = (1 + x)⁻¹ := by
      rw [div_pow, hsq, hx]
      field_simp
    have hexp : (1 + x)⁻¹ ≤ Real.exp (-(x / 25)) := by
      have hp : 0 < 1 + x := by linarith
      have h2 := Real.one_sub_inv_le_log_of_pos hp
      have h3 : x / 25 ≤ 1 - (1 + x)⁻¹ := by
        have e : 1 - (1 + x)⁻¹ = x / (1 + x) := by
          field_simp
          ring
        rw [e]
        exact div_le_div_of_nonneg_left hx0 hp (by linarith)
      rw [← Real.exp_log (inv_pos.2 hp), Real.log_inv]
      exact Real.exp_le_exp.2 (neg_le_neg (h3.trans h2))
    have hg : (1 - r) / ‖1 - r * cexp (θ * I)‖ ≤ Real.exp (-(θ ^ 2 / (20 * π ^ 2))) := by
      refine (pow_le_pow_iff_left₀ (div_nonneg h1r.le (norm_nonneg _)) (Real.exp_nonneg _)
        two_ne_zero).1 ?_
      rw [hratio, ← Real.exp_nat_mul]
      refine hexp.trans (Real.exp_le_exp.2 ?_)
      have e : ((2 : ℕ) : ℝ) * -(θ ^ 2 / (20 * π ^ 2)) = -((3 * θ ^ 2 / π ^ 2) / 30) := by
        push_cast
        ring
      rw [e]
      have : 0 ≤ 3 * θ ^ 2 / π ^ 2 := by positivity
      linarith
    have e1 : ‖r * cexp (θ * I) / (1 - r * cexp (θ * I))‖
        = r / (1 - r) * ((1 - r) / ‖1 - r * cexp (θ * I)‖) := by
      rw [norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr0.le]
      field_simp
    rw [norm_mul, e0, Complex.norm_exp_ofReal_mul_I, mul_one, norm_pow, e1, mul_pow, ← hV]
    refine mul_le_mul_of_nonneg_left ?_ hV0
    refine (pow_le_pow_left₀ (div_nonneg h1r.le (norm_nonneg _)) hg _).trans_eq ?_
    rw [← Real.exp_nat_mul, hB]
    congr 1
    push_cast
    ring
  have h := integral_negBinomial hr0 hr1 j d hd
  have hπ : -π ≤ π := by linarith [Real.pi_pos]
  have hi := integrable_exp_neg_mul_sq hB0
  have h2 : ‖∫ θ in (-π)..π, (r * cexp (θ * I) / (1 - r * cexp (θ * I))) ^ (j + 1)
      * cexp (-(d * θ * I))‖ ≤ V * Real.sqrt (π / B) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le hπ
      (g := fun θ => V * Real.exp (-B * θ ^ 2)) (ae_of_all _ fun θ hθ => ?_)
      ((hi.const_mul V).intervalIntegrable)).trans ?_
    · exact hbound θ (abs_le.2 ⟨hθ.1.le, hθ.2⟩)
    · rw [intervalIntegral.integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ hV0
      rw [← integral_gaussian, intervalIntegral.integral_of_le hπ]
      exact setIntegral_le_integral hi (ae_of_all _ fun _ => (Real.exp_pos _).le)
  rw [h] at h2
  have e2 : ‖(2 * π : ℂ) * (((d - 1).choose j : ℂ) * (r : ℂ) ^ d)‖
      = 2 * π * (((d - 1).choose j : ℝ) * r ^ d) := by
    rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_ofNat,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Real.norm_of_nonneg hr0.le]
  rw [e2] at h2
  have h3 : Real.sqrt (π / B) ≤ 2 * π * (5 / Real.sqrt (j + 1)) := by
    have e : π / B = (π * Real.sqrt (20 * π) / Real.sqrt (j + 1)) ^ 2 := by
      rw [hB, div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hj.le]
      field_simp
    rw [e, Real.sqrt_sq (by positivity)]
    have h4 : Real.sqrt (20 * π) ≤ 10 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith [Real.pi_le_four]
    have h5 : π * Real.sqrt (20 * π) ≤ 2 * π * 5 := by
      have := mul_le_mul_of_nonneg_left h4 Real.pi_pos.le
      linarith
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h5 (Real.sqrt_nonneg _)
  have h6 : 2 * π * (((d - 1).choose j : ℝ) * r ^ d)
      ≤ 2 * π * (V * (5 / Real.sqrt (j + 1))) := by
    refine h2.trans ((mul_le_mul_of_nonneg_left h3 hV0).trans_eq ?_)
    ring
  exact le_of_mul_le_mul_left h6 (by positivity)

/-- **The tilted bound.** -/
theorem choose_half_le_exp {lam : ℝ} (hlam : |lam| ≤ 1 / 8) (j d : ℕ) (hd : 1 ≤ d) :
    ((d - 1).choose j : ℝ) * (1 / 2) ^ d
      ≤ 5 / Real.sqrt (j + 1)
        * Real.exp (3 * lam ^ 2 * (j + 1) + lam * (2 * (j + 1) - d)) := by
  have hl := abs_le.1 hlam
  set r : ℝ := Real.exp lam / 2 with hr
  have hu : Real.exp lam ≤ 8 / 7 := by
    have h := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 8) (by norm_num) (by norm_num)
    refine (Real.exp_le_exp.2 hl.2).trans (h.le.trans (by norm_num))
  have hlo : 7 / 8 ≤ Real.exp lam := by
    have := Real.add_one_le_exp lam
    linarith [hl.1]
  have h := choose_mul_pow_le (r := r) (by rw [hr]; linarith) (by rw [hr]; linarith) j d hd
  have h2r : 0 < 2 - Real.exp lam := by linarith
  have e1 : ((d - 1).choose j : ℝ) * (1 / 2) ^ d
      = ((d - 1).choose j : ℝ) * r ^ d * Real.exp (-(lam * d)) := by
    have : r ^ d * Real.exp (-(lam * d)) = (1 / 2) ^ d := by
      have e : Real.exp (-(lam * d)) = (Real.exp lam)⁻¹ ^ d := by
        rw [← Real.exp_neg, ← Real.exp_nat_mul]
        congr 1
        ring
      rw [e, ← mul_pow, hr]
      congr 1
      field_simp
    rw [mul_assoc, this]
  have e2 : r / (1 - r) = Real.exp lam / (2 - Real.exp lam) := by
    rw [hr]
    field_simp
  have h3 : Real.exp lam / (2 - Real.exp lam) ≤ Real.exp (2 * lam + 3 * lam ^ 2) := by
    have hn := norm_log_two_sub_exp (η := (lam : ℂ)) (by rwa [Complex.norm_real, Real.norm_eq_abs])
    have e : Complex.log (2 - cexp lam) + lam + lam ^ 2 + lam ^ 3
        = ((Real.log (2 - Real.exp lam) + lam + lam ^ 2 + lam ^ 3 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_exp]
      have : (2 : ℂ) - (Real.exp lam : ℂ) = ((2 - Real.exp lam : ℝ) : ℂ) := by push_cast; ring
      rw [this, ← Complex.ofReal_log h2r.le]
      push_cast
      ring
    rw [e, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at hn
    have h4 := neg_le_of_abs_le hn
    have h5 : |lam| ^ 4 = lam ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
    rw [h5] at h4
    have h6 : lam ^ 3 ≤ lam ^ 2 * (1 / 8) := by
      have := mul_le_mul_of_nonneg_left hl.2 (sq_nonneg lam)
      have e : lam ^ 3 = lam ^ 2 * lam := by ring
      linarith
    have h7 : lam ^ 4 ≤ lam ^ 2 * (1 / 64) := by
      have h8 : lam ^ 2 ≤ 1 / 64 := by nlinarith
      have := mul_le_mul_of_nonneg_left h8 (sq_nonneg lam)
      have e : lam ^ 4 = lam ^ 2 * lam ^ 2 := by ring
      linarith
    have h9 : -lam - 3 * lam ^ 2 + lam * 0 ≤ Real.log (2 - Real.exp lam) := by
      have := sq_nonneg lam
      linarith
    rw [div_le_iff₀ h2r]
    have h10 : Real.exp (-lam - 3 * lam ^ 2) ≤ 2 - Real.exp lam := by
      rw [← Real.exp_log h2r]
      exact Real.exp_le_exp.2 (by linarith)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h10 (Real.exp_nonneg _))
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e2] at h
  have h11 := h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (div_nonneg (Real.exp_nonneg _) h2r.le) h3 (j + 1))
    (div_nonneg (by norm_num) (Real.sqrt_nonneg _)))
  rw [e1]
  refine (mul_le_mul_of_nonneg_right h11 (Real.exp_nonneg _)).trans_eq ?_
  rw [← Real.exp_nat_mul, mul_comm (Real.exp _) (5 / _), mul_assoc, ← Real.exp_add]
  congr 2
  push_cast
  ring

end FiniteRangeExclusion.Tasep
