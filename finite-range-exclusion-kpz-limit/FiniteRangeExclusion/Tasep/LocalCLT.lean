/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.Steep
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# The local limit theorem for sums of geometric variables

The probability `choose (d-1) j * 2^(-d)` that `j + 1` geometric variables sum to `d`,
rescaled, tends to the heat kernel.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Complex
open scoped Topology Real

namespace FiniteRangeExclusion.Tasep

/-- The characteristic function of the geometric step. -/
noncomputable def geoChar (θ : ℝ) : ℂ := cexp (θ * I) / (2 - cexp (θ * I))

theorem norm_two_sub_exp_sq (θ : ℝ) :
    ‖2 - cexp (θ * I)‖ ^ 2 = 1 + 4 * (1 - Real.cos θ) := by
  have h1 : (cexp (θ * I)).re = Real.cos θ := Complex.exp_ofReal_mul_I_re θ
  have h2 : (cexp (θ * I)).im = Real.sin θ := Complex.exp_ofReal_mul_I_im θ
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, h1, h2, Complex.re_ofNat, Complex.im_ofNat]
  linear_combination Real.sin_sq_add_cos_sq θ

theorem two_sub_exp_ne_zero (θ : ℝ) : 2 - cexp (θ * I) ≠ 0 := by
  intro h
  have := norm_two_sub_exp_sq θ
  rw [h, norm_zero] at this
  have := Real.cos_le_one θ
  nlinarith

theorem continuous_geoChar : Continuous geoChar :=
  (by fun_prop : Continuous fun θ : ℝ => cexp (θ * I)).div
    (by fun_prop : Continuous fun θ : ℝ => 2 - cexp (θ * I)) two_sub_exp_ne_zero

theorem norm_geoChar_le {θ : ℝ} (hθ : |θ| ≤ π) :
    ‖geoChar θ‖ ≤ Real.exp (-(4 / (9 * π ^ 2)) * θ ^ 2) := by
  set x : ℝ := 4 * (1 - Real.cos θ) with hx
  have hx0 : 0 ≤ x := by
    have := Real.cos_le_one θ
    rw [hx]; linarith
  have hx8 : x ≤ 8 := by
    have := Real.neg_one_le_cos θ
    rw [hx]; linarith
  have hx1 : 8 * θ ^ 2 / π ^ 2 ≤ x := by
    have := Real.cos_le_one_sub_mul_cos_sq hθ
    have e : 8 * θ ^ 2 / π ^ 2 = 4 * (2 / π ^ 2 * θ ^ 2) := by ring
    rw [e, hx]
    linarith
  have h1 : (1 + x)⁻¹ ≤ Real.exp (-(x / 9)) := by
    have hp : 0 < 1 + x := by linarith
    have h2 := Real.one_sub_inv_le_log_of_pos hp
    have h3 : x / 9 ≤ 1 - (1 + x)⁻¹ := by
      have e : 1 - (1 + x)⁻¹ = x / (1 + x) := by
        field_simp
        ring
      rw [e]
      exact div_le_div_of_nonneg_left hx0 hp (by linarith)
    rw [← Real.exp_log (inv_pos.2 hp), Real.log_inv]
    exact Real.exp_le_exp.2 (neg_le_neg (h3.trans h2))
  have hsq : ‖geoChar θ‖ ^ 2 = (1 + x)⁻¹ := by
    rw [geoChar, norm_div, Complex.norm_exp_ofReal_mul_I, div_pow, one_pow,
      norm_two_sub_exp_sq, one_div]
  have h4 : ‖geoChar θ‖ ^ 2 ≤ Real.exp (-(4 / (9 * π ^ 2)) * θ ^ 2) ^ 2 := by
    rw [hsq, ← Real.exp_nat_mul]
    refine h1.trans (Real.exp_le_exp.2 ?_)
    have e : ((2 : ℕ) : ℝ) * (-(4 / (9 * π ^ 2)) * θ ^ 2) = -((8 * θ ^ 2 / π ^ 2) / 9) := by
      push_cast
      ring
    rw [e]
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_nonneg _) two_ne_zero).1 h4

theorem integral_exp_int_mul_I (m : ℤ) :
    ∫ θ in (-π)..π, cexp (m * I * θ) = if m = 0 then (2 * π : ℂ) else 0 := by
  split_ifs with h
  · subst h
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      sub_neg_eq_add, Complex.real_smul, mul_one]
    push_cast
    ring
  have hc : (m : ℂ) * I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 h) I_ne_zero
  rw [integral_exp_mul_complex hc]
  have e : cexp (m * I * (π : ℝ)) = cexp (m * I * ((-π : ℝ) : ℂ)) := by
    have : (m : ℂ) * I * (π : ℝ) = m * I * ((-π : ℝ) : ℂ) + m * (2 * π * I) := by
      push_cast
      ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [e, sub_self, zero_div]

/-- **Fourier inversion** for the sum of `j + 1` geometric variables. -/
theorem integral_geoChar (j d : ℕ) (hd : 1 ≤ d) :
    ∫ θ in (-π)..π, geoChar θ ^ (j + 1) * cexp (-(d * θ * I))
      = 2 * π * (((d - 1).choose j : ℂ) * (1 / 2) ^ d) := by
  set F : ℕ → ℝ → ℂ := fun n θ => (((n + j).choose j : ℂ) * (1 / 2) ^ (n + j + 1))
    * cexp (((n + j + 1 : ℕ) - (d : ℕ) : ℤ) * I * θ) with hF
  set b : ℕ → ℝ := fun n => ((n + j).choose j : ℝ) * (1 / 2) ^ (n + j + 1) with hb
  have hbs : Summable b := by
    have h := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) j (r := 1 / 2)
      (by norm_num)).summable
    refine (h.mul_right ((1 / 2) ^ (j + 1))).congr fun n => ?_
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
      Complex.norm_natCast]
    norm_num
  have hsum : ∀ θ : ℝ, HasSum (fun n => F n θ)
      (geoChar θ ^ (j + 1) * cexp (-(d * θ * I))) := by
    intro θ
    set z : ℂ := cexp (θ * I) / 2 with hz
    have hz1 : ‖z‖ < 1 := by
      rw [hz, norm_div, Complex.norm_exp_ofReal_mul_I]
      norm_num
    have h := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℂ) j hz1).mul_left
      (z ^ (j + 1) * cexp (-(d * θ * I)))
    have hz2 : 1 - z ≠ 0 := by
      intro h0
      have : z = 1 := by linear_combination -h0
      rw [this, norm_one] at hz1
      exact lt_irrefl _ hz1
    have e1 : z ^ (j + 1) * cexp (-(d * θ * I)) * (1 / (1 - z) ^ (j + 1))
        = geoChar θ ^ (j + 1) * cexp (-(d * θ * I)) := by
      have : geoChar θ = z / (1 - z) := by
        rw [geoChar, hz]
        have := two_sub_exp_ne_zero θ
        field_simp
      have key : ∀ a b E : ℂ, a ^ (j + 1) * E * (1 / b ^ (j + 1))
          = a ^ (j + 1) / b ^ (j + 1) * E := fun a b E => by ring
      rw [this, div_pow z (1 - z)]
      exact key _ _ _
    rw [e1] at h
    refine h.congr_fun fun n => ?_
    have e2 : cexp (((n + j + 1 : ℕ) - (d : ℕ) : ℤ) * I * θ)
        = cexp (θ * I) ^ (n + j + 1) * cexp (-(d * θ * I)) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp only [hF]
    rw [e2, hz]
    ring
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := -π) (b := π) (F := F)
    (f := fun θ => geoChar θ ^ (j + 1) * cexp (-(d * θ * I))) (fun n _ => b n)
    (fun n => (by fun_prop : Continuous (F n)).aestronglyMeasurable)
    (fun n => ae_of_all _ fun θ _ => (hnorm n θ).le)
    (ae_of_all _ fun _ _ => hbs) intervalIntegrable_const
    (ae_of_all _ fun θ _ => hsum θ)
  rw [← h.tsum_eq]
  have hI : ∀ n, ∫ θ in (-π)..π, F n θ
      = (((n + j).choose j : ℂ) * (1 / 2) ^ (n + j + 1))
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
/-- **The local limit theorem.** -/
theorem tendsto_choose_heat {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {δ : α → ℝ} {j d : α → ℕ} {σ u : ℝ} (hσ : 0 < σ) (hpos : ∀ᶠ i in l, 0 < δ i)
    (h0 : Tendsto δ l (𝓝 0)) (hj : Tendsto (fun i => δ i ^ 2 * (j i + 1)) l (𝓝 σ))
    (hd : Tendsto (fun i => δ i * ((d i : ℝ) - 2 * (j i + 1))) l (𝓝 u)) :
    Tendsto (fun i => (δ i)⁻¹ * (((d i - 1).choose (j i) : ℝ) * (1 / 2) ^ (d i))) l
      (𝓝 (Real.exp (-u ^ 2 / (4 * σ)) / Real.sqrt (4 * π * σ))) := by
  have hd1 : ∀ᶠ i in l, 1 ≤ d i := by
    have h1 : Tendsto (fun i => δ i * (δ i * ((d i : ℝ) - 2 * (j i + 1)))
        + 2 * (δ i ^ 2 * (j i + 1))) l (𝓝 (0 * u + 2 * σ)) :=
      (h0.mul hd).add (hj.const_mul 2)
    rw [zero_mul, zero_add] at h1
    filter_upwards [h1.eventually_const_lt (show (0 : ℝ) < 2 * σ by linarith)] with i hi
    have e : δ i * (δ i * ((d i : ℝ) - 2 * (j i + 1))) + 2 * (δ i ^ 2 * (j i + 1))
        = δ i ^ 2 * d i := by ring
    rw [e] at hi
    rcases Nat.eq_zero_or_pos (d i) with h | h
    · rw [h, Nat.cast_zero, mul_zero] at hi
      exact absurd hi (lt_irrefl _)
    · exact h
  set G : α → ℝ → ℂ := fun i θ => geoChar θ ^ (j i + 1) * cexp (-((d i) * θ * I)) with hG
  have hGc : ∀ i, Continuous (G i) := fun i =>
    (continuous_geoChar.pow _).mul (by fun_prop)
  set H : α → ℝ → ℂ := fun i => Set.indicator (Set.Ioc (-(π / δ i)) (π / δ i))
    (fun s => G i (δ i * s)) with hH
  have hbound : ∀ᶠ i in l, ∀ s, ‖H i s‖ ≤ Real.exp (-(2 * σ / (9 * π ^ 2)) * s ^ 2) := by
    filter_upwards [hpos, hj.eventually_const_le (show σ / 2 < σ by linarith)] with i hp hk s
    simp only [hH, Set.indicator_apply]
    split_ifs with hs
    swap
    · rw [norm_zero]
      positivity
    have hθ : |δ i * s| ≤ π := by
      rw [abs_mul, abs_of_pos hp]
      have : |s| ≤ π / δ i := abs_le.2 ⟨hs.1.le, hs.2⟩
      rw [le_div_iff₀ hp] at this
      linarith
    have e1 : ‖cexp (-((d i) * (δ i * s : ℝ) * I))‖ = 1 := by
      have : -(((d i : ℕ) : ℂ) * (δ i * s : ℝ) * I)
          = ((-((d i) * (δ i * s)) : ℝ) : ℂ) * I := by
        push_cast
        ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    simp only [hG]
    rw [norm_mul, e1, mul_one, norm_pow]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_geoChar_le hθ) _).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have e2 : ((j i + 1 : ℕ) : ℝ) * (-(4 / (9 * π ^ 2)) * (δ i * s) ^ 2)
        = -((δ i ^ 2 * (j i + 1)) * (4 / (9 * π ^ 2) * s ^ 2)) := by
      push_cast
      ring
    have e3 : -(2 * σ / (9 * π ^ 2)) * s ^ 2 = -(σ / 2 * (4 / (9 * π ^ 2) * s ^ 2)) := by
      ring
    rw [e2, e3]
    exact neg_le_neg (mul_le_mul_of_nonneg_right hk (by positivity))
  have hlim : ∀ s : ℝ, Tendsto (fun i => H i s) l (𝓝 (cexp (-σ * s ^ 2 + -(u * I) * s + 0))) := by
    intro s
    set η : α → ℂ := fun i => (δ i * s : ℝ) * I with hη
    set R : α → ℂ := fun i => Complex.log (2 - cexp (η i)) + η i + η i ^ 2 + η i ^ 3 with hR
    have hηn : ∀ i, 0 < δ i → ‖η i‖ = δ i * |s| := by
      intro i hp
      simp only [hη]
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos hp]
    have hsmall : ∀ᶠ i in l, ‖η i‖ ≤ 1 / 8 := by
      have h1 := h0.mul_const |s|
      rw [zero_mul] at h1
      filter_upwards [h1.eventually_le_const (show (0 : ℝ) < 1 / 8 by norm_num), hpos]
        with i hi hp
      rwa [hηn i hp]
    have hkR : Tendsto (fun i => ((j i + 1 : ℕ) : ℂ) * R i) l (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun i => (δ i ^ 2 * (j i + 1)) * (10 * s ^ 4 * δ i ^ 2))
        ?_ ?_
      · filter_upwards [hsmall, hpos] with i hi hp
        rw [norm_mul, Complex.norm_natCast]
        refine (mul_le_mul_of_nonneg_left (norm_log_two_sub_exp hi)
          (Nat.cast_nonneg _)).trans (le_of_eq ?_)
        rw [hηn i hp, mul_pow, pow_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ s ^ 4)]
        push_cast
        ring
      · have := hj.mul ((h0.pow 2).const_mul (10 * s ^ 4))
        simpa using this
    have hjc : Tendsto (fun i => ((δ i ^ 2 * (j i + 1) : ℝ) : ℂ)) l (𝓝 (σ : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hj
    have hdc : Tendsto (fun i => ((δ i * ((d i : ℝ) - 2 * (j i + 1)) : ℝ) : ℂ)) l (𝓝 (u : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hd
    have h0c : Tendsto (fun i => (δ i : ℂ)) l (𝓝 0) := by
      have := (Complex.continuous_ofReal.tendsto 0).comp h0
      rwa [Complex.ofReal_zero] at this
    have hmain := ((((hjc.mul_const (-(s : ℂ) ^ 2)).add
      ((hjc.mul h0c).mul_const (-(I * (s : ℂ) ^ 3)))).sub hkR).add
      (hdc.mul_const (-(s * I))))
    have hl : (σ : ℂ) * -(s : ℂ) ^ 2 + σ * 0 * -(I * (s : ℂ) ^ 3) - 0 + u * -(s * I)
        = -σ * s ^ 2 + -(u * I) * s + 0 := by ring
    rw [hl] at hmain
    refine ((Complex.continuous_exp.tendsto _).comp hmain).congr' ?_
    have hbig : ∀ᶠ i in l, δ i * (|s| + 1) ≤ π := by
      have := h0.mul_const (|s| + 1)
      rw [zero_mul] at this
      exact this.eventually_le_const Real.pi_pos
    filter_upwards [hpos, hbig] with i hp hb
    have hs : s ∈ Set.Ioc (-(π / δ i)) (π / δ i) := by
      have h1 : |s| + 1 ≤ π / δ i := by
        rw [le_div_iff₀ hp]
        linarith
      have h3 := abs_le.1 (le_refl |s|)
      exact ⟨by linarith, by linarith⟩
    have hchar : geoChar (δ i * s) = cexp (η i ^ 2 + η i ^ 3 - R i) * cexp (η i * 2) := by
      have hne := two_sub_exp_ne_zero (δ i * s)
      have e1 : η i ^ 2 + η i ^ 3 - R i = -η i - Complex.log (2 - cexp (η i)) := by
        simp only [hR]
        ring
      rw [e1, Complex.exp_sub, Complex.exp_log hne, geoChar, div_mul_eq_mul_div,
        ← Complex.exp_add]
      congr 2
      simp only [hη]
      ring
    simp only [Function.comp, hH]
    rw [Set.indicator_of_mem hs]
    simp only [hG]
    rw [hchar, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1
    simp only [hη]
    push_cast
    linear_combination ((j i + 1 : ℂ) * (δ i : ℂ) ^ 2 * (s : ℂ) ^ 2
      + (j i + 1 : ℂ) * (δ i : ℂ) ^ 3 * (s : ℂ) ^ 3 * I) * (-I_sq)
  have hdct : Tendsto (fun i => ∫ s, H i s) l
      (𝓝 (∫ s : ℝ, cexp (-σ * s ^ 2 + -(u * I) * s + 0))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s => Real.exp (-(2 * σ / (9 * π ^ 2)) * s ^ 2))
      (.of_forall fun i => ?_) (hbound.mono fun i hi => .of_forall hi)
      (integrable_exp_neg_mul_sq (by positivity)) (.of_forall hlim)
    exact (((hGc i).comp (continuous_const.mul continuous_id)).aestronglyMeasurable).indicator
      measurableSet_Ioc
  have hval : (2 * π : ℂ)⁻¹ * ∫ s : ℝ, cexp (-σ * s ^ 2 + -(u * I) * s + 0)
      = ((Real.exp (-u ^ 2 / (4 * σ)) / Real.sqrt (4 * π * σ) : ℝ) : ℂ) := by
    rw [integral_cexp_quadratic (by simpa using hσ)]
    have e1 : (π : ℂ) / -(-σ : ℂ) = ((π / σ : ℝ) : ℂ) := by
      push_cast
      ring
    have e2 : (0 : ℂ) - (-(u * I)) ^ 2 / (4 * (-σ : ℂ)) = ((-u ^ 2 / (4 * σ) : ℝ) : ℂ) := by
      push_cast
      rw [neg_sq, mul_pow, I_sq]
      ring
    have e3 : ((π / σ : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt (π / σ) : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
      norm_num
    rw [e1, e2, e3, ← Complex.ofReal_exp]
    have e4 : Real.sqrt (π / σ) / (2 * π) = (Real.sqrt (4 * π * σ))⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [div_mul_eq_mul_div, ← Real.sqrt_mul (by positivity)]
      have : π / σ * (4 * π * σ) = (2 * π) ^ 2 := by
        field_simp
        ring
      rw [this, Real.sqrt_sq (by positivity), div_self (by positivity)]
    rw [div_eq_mul_inv (Real.exp _), ← e4]
    push_cast
    ring
  have hfin := hdct.const_mul (2 * π : ℂ)⁻¹
  rw [hval] at hfin
  have hfin' : Tendsto (fun i => (((δ i)⁻¹ * (((d i - 1).choose (j i) : ℝ) * (1 / 2) ^ (d i))
      : ℝ) : ℂ)) l (𝓝 ((Real.exp (-u ^ 2 / (4 * σ)) / Real.sqrt (4 * π * σ) : ℝ) : ℂ)) := by
    refine hfin.congr' ?_
    filter_upwards [hpos, hd1] with i hp h1
    have hπ : -(π / δ i) ≤ π / δ i := by
      have : 0 ≤ π / δ i := by positivity
      linarith
    simp only [hH]
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hπ,
      intervalIntegral.integral_comp_mul_left (G i) hp.ne']
    have e1 : δ i * -(π / δ i) = -π := by field_simp
    have e2 : δ i * (π / δ i) = π := by field_simp
    have h2 : ∫ θ in (-π)..π, G i θ
        = 2 * π * ((((d i) - 1).choose (j i) : ℂ) * (1 / 2) ^ (d i)) :=
      integral_geoChar (j i) (d i) h1
    rw [e1, e2, h2, Complex.real_smul]
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp
  exact_mod_cast (Complex.continuous_re.tendsto _).comp hfin'

end FiniteRangeExclusion.Tasep
