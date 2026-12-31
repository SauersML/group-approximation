/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Sums of many independent terms do not concentrate

The written proof of the lower bound for the wandering uses the theorem of Berry and Esseen, which
Mathlib does not have. Only one consequence is needed: a sum of `k` independent copies of a variable
of variance `σ²` falls into a given interval of length `2K` with probability at most
`C K / (σ √k)` plus a term from the third moment. This is proved here directly (`small_ball_sum`).
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal

namespace ProximityRoutesKPZ
namespace SmallBall

/-- `cos u ≤ 1 - u²/2 + |u|³/6`. -/
lemma cos_le_cube (u : ℝ) : Real.cos u ≤ 1 - u ^ 2 / 2 + |u| ^ 3 / 6 := by
  have key : ∀ x : ℝ, 0 ≤ x → Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 3 / 6 := by
    intro x hx
    have hmono : MonotoneOn (fun y : ℝ => 1 - y ^ 2 / 2 + y ^ 3 / 6 - Real.cos y)
        (Set.Ici 0) := by
      have hd : ∀ y : ℝ, HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2 + y ^ 3 / 6 - Real.cos y)
          (-y + y ^ 2 / 2 + Real.sin y) y := by
        intro y
        have h := ((((hasDerivAt_pow 2 y).div_const 2).const_sub 1).add
          ((hasDerivAt_pow 3 y).div_const 6)).sub (Real.hasDerivAt_cos y)
        refine h.congr_deriv ?_
        push_cast
        ring
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun y _ => (hd y).continuousAt.continuousWithinAt)
        (fun y _ => (hd y).hasDerivWithinAt) (fun y hy => ?_)
      rw [interior_Ici] at hy
      have hsin : y - y ^ 3 / 6 ≤ Real.sin y := by
        rcases eq_or_lt_of_le (le_of_lt (Set.mem_Ioi.1 hy)) with h | h
        · simp [← h]
        · exact Real.sin_ge_sub_cube h.le
      rcases le_total y 3 with h3 | h3
      · nlinarith [sq_nonneg y, mul_nonneg (sq_nonneg y) (sub_nonneg.2 h3)]
      · have := Real.neg_one_le_sin y
        nlinarith [mul_nonneg (sub_nonneg.2 h3) (le_of_lt (Set.mem_Ioi.1 hy))]
    have := hmono Set.self_mem_Ici (Set.mem_Ici.2 hx) hx
    simp only [Real.cos_zero] at this
    norm_num at this
    linarith
  have := key |u| (abs_nonneg u)
  rwa [Real.cos_abs, sq_abs] at this

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

/-- The square of the modulus of the characteristic function, as an integral over two copies. -/
lemma norm_sq_charFun (t : ℝ) :
    ‖charFun ν t‖ ^ 2 = ∫ p : ℝ × ℝ, Real.cos (t * (p.1 - p.2)) ∂(ν.prod ν) := by
  have h1 : (charFun ν t) * (starRingEnd ℂ) (charFun ν t)
      = ∫ p : ℝ × ℝ, cexp ((t * (p.1 - p.2) : ℝ) * I) ∂(ν.prod ν) := by
    rw [← charFun_neg, charFun_apply_real, charFun_apply_real, ← integral_prod_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  have hint : Integrable (fun p : ℝ × ℝ => cexp ((t * (p.1 - p.2) : ℝ) * I)) (ν.prod ν) := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun p => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  rw [Complex.mul_conj'] at h1
  have h2 := congrArg Complex.re h1
  rw [← Complex.ofReal_pow, Complex.ofReal_re] at h2
  rw [h2, ← RCLike.re_to_complex, ← integral_re hint]
  exact integral_congr_ae (ae_of_all _ fun p => Complex.exp_ofReal_mul_I_re _)

variable (h3 : MemLp (fun x : ℝ => x) 3 ν)
include h3

/-- Near `0` the characteristic function is below a Gaussian. -/
lemma norm_sq_charFun_le {m σ2 ρ t : ℝ} (hm : m = ∫ x, x ∂ν) (hσ : σ2 = ∫ x, (x - m) ^ 2 ∂ν)
    (hρ : ρ = ∫ x, |x - m| ^ 3 ∂ν) (ht : 8 * ρ * |t| ≤ 3 * σ2) :
    ‖charFun ν t‖ ^ 2 ≤ Real.exp (-(σ2 * t ^ 2 / 2)) := by
  have hY : MemLp (fun x : ℝ => x - m) 3 ν := h3.sub (memLp_const m)
  have h1 : Integrable (fun x : ℝ => x - m) ν := hY.integrable (by norm_num)
  have h2 : Integrable (fun x : ℝ => (x - m) ^ 2) ν :=
    (hY.mono_exponent (p := 2) (by norm_num)).integrable_sq
  have h3' : Integrable (fun x : ℝ => |x - m| ^ 3) ν := by
    simpa [Real.norm_eq_abs] using hY.integrable_norm_pow (p := 3) (by norm_num)
  have hmean : ∫ x, (x - m) ∂ν = 0 := by
    have hx : Integrable (fun x : ℝ => x) ν := h3.integrable (by norm_num)
    rw [integral_sub hx (integrable_const m), integral_const, ← hm]
    simp
  have hsq : Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) (ν.prod ν) := by
    have e : (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) = fun p =>
        (p.1 - m) ^ 2 * 1 + 1 * (p.2 - m) ^ 2 - 2 * ((p.1 - m) * (p.2 - m)) := by
      funext p; ring
    rw [e]
    exact ((h2.mul_prod (integrable_const 1)).add ((integrable_const 1).mul_prod h2)).sub
      ((h1.mul_prod h1).const_mul 2)
  have hsqv : ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂(ν.prod ν) = 2 * σ2 := by
    have e : (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) = fun p =>
        (p.1 - m) ^ 2 * 1 + 1 * (p.2 - m) ^ 2 - 2 * ((p.1 - m) * (p.2 - m)) := by
      funext p; ring
    have i1 : Integrable (fun p : ℝ × ℝ => (p.1 - m) ^ 2 * 1) (ν.prod ν) :=
      h2.mul_prod (integrable_const 1)
    have i2 : Integrable (fun p : ℝ × ℝ => 1 * (p.2 - m) ^ 2) (ν.prod ν) :=
      (integrable_const 1).mul_prod h2
    have i3 : Integrable (fun p : ℝ × ℝ => 2 * ((p.1 - m) * (p.2 - m))) (ν.prod ν) :=
      (h1.mul_prod h1).const_mul 2
    have i12 : Integrable (fun p : ℝ × ℝ => (p.1 - m) ^ 2 * 1 + 1 * (p.2 - m) ^ 2)
        (ν.prod ν) := i1.add i2
    rw [e, integral_sub i12 i3, integral_add i1 i2,
      integral_prod_mul (fun x => (x - m) ^ 2) (fun _ => (1 : ℝ)),
      integral_prod_mul (fun _ => (1 : ℝ)) (fun x => (x - m) ^ 2), integral_const_mul,
      integral_prod_mul (fun x => x - m) (fun x => x - m), hmean]
    simp [← hσ]
    ring
  set g : ℝ × ℝ → ℝ := fun p => 4 * (|p.1 - m| ^ 3 * 1 + 1 * |p.2 - m| ^ 3) with hg
  have hgi : Integrable g (ν.prod ν) :=
    ((h3'.mul_prod (integrable_const 1)).add ((integrable_const 1).mul_prod h3')).const_mul 4
  have hgv : ∫ p, g p ∂(ν.prod ν) = 8 * ρ := by
    have i1 : Integrable (fun p : ℝ × ℝ => |p.1 - m| ^ 3 * 1) (ν.prod ν) :=
      h3'.mul_prod (integrable_const 1)
    have i2 : Integrable (fun p : ℝ × ℝ => 1 * |p.2 - m| ^ 3) (ν.prod ν) :=
      (integrable_const 1).mul_prod h3'
    rw [hg, integral_const_mul, integral_add i1 i2,
      integral_prod_mul (fun x => |x - m| ^ 3) (fun _ => (1 : ℝ)),
      integral_prod_mul (fun _ => (1 : ℝ)) (fun x => |x - m| ^ 3)]
    simp [← hρ]
    ring
  have hpt : ∀ p : ℝ × ℝ, Real.cos (t * (p.1 - p.2)) ≤
      1 - t ^ 2 / 2 * (p.1 - p.2) ^ 2 + |t| ^ 3 / 6 * g p := by
    intro p
    have hc := cos_le_cube (t * (p.1 - p.2))
    have hb : |p.1 - p.2| ^ 3 ≤ g p := by
      have htri : |p.1 - p.2| ≤ |p.1 - m| + |p.2 - m| := by
        have := abs_sub_le p.1 m p.2
        rwa [abs_sub_comm m p.2] at this
      have ha := abs_nonneg (p.1 - m)
      have hb := abs_nonneg (p.2 - m)
      calc |p.1 - p.2| ^ 3 ≤ (|p.1 - m| + |p.2 - m|) ^ 3 :=
            pow_le_pow_left₀ (abs_nonneg _) htri 3
        _ ≤ g p := by
          simp only [hg]
          nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (|p.1 - m| - |p.2 - m|))]
    rw [abs_mul, mul_pow, mul_pow] at hc
    have := mul_le_mul_of_nonneg_left hb (pow_nonneg (abs_nonneg t) 3)
    nlinarith
  have hcos : Integrable (fun p : ℝ × ℝ => Real.cos (t * (p.1 - p.2))) (ν.prod ν) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have j1 : Integrable (fun _ : ℝ × ℝ => (1 : ℝ)) (ν.prod ν) := integrable_const 1
  have j2 : Integrable (fun p : ℝ × ℝ => t ^ 2 / 2 * (p.1 - p.2) ^ 2) (ν.prod ν) :=
    hsq.const_mul _
  have j3 : Integrable (fun p => |t| ^ 3 / 6 * g p) (ν.prod ν) := hgi.const_mul _
  have j4 : Integrable (fun p : ℝ × ℝ => 1 - t ^ 2 / 2 * (p.1 - p.2) ^ 2) (ν.prod ν) := j1.sub j2
  have j5 : Integrable (fun p : ℝ × ℝ => 1 - t ^ 2 / 2 * (p.1 - p.2) ^ 2 + |t| ^ 3 / 6 * g p)
      (ν.prod ν) := j4.add j3
  have hint := integral_mono hcos j5 hpt
  rw [integral_add j4 j3, integral_sub j1 j2, integral_const_mul, integral_const_mul,
    hsqv, hgv] at hint
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at hint
  rw [← norm_sq_charFun] at hint
  refine hint.trans (le_trans ?_ (Real.add_one_le_exp _))
  have ht3 : |t| ^ 3 = t ^ 2 * |t| := by rw [pow_succ, sq_abs]
  rw [ht3]
  nlinarith [mul_le_mul_of_nonneg_left ht (sq_nonneg t)]

omit h3 in
/-- A Gaussian average of `exp (-c t²)`. -/
lemma integral_exp_neg_sq_gaussian (v : ℝ≥0) (hv : v ≠ 0) {c : ℝ} (hc : 0 ≤ c) :
    ∫ t, Real.exp (-(c * t ^ 2)) ∂gaussianReal 0 v = 1 / Real.sqrt (1 + 2 * c * v) := by
  have hv' : (0 : ℝ) < v := by positivity
  rw [integral_gaussianReal_eq_integral_smul hv]
  have e : ∀ t : ℝ, gaussianPDFReal 0 v t • Real.exp (-(c * t ^ 2))
      = (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(c + 1 / (2 * v)) * t ^ 2) := by
    intro t
    rw [gaussianPDFReal, smul_eq_mul, mul_assoc, ← Real.exp_add]
    congr 2
    field_simp
    ring
  simp_rw [e]
  rw [integral_const_mul, integral_gaussian, ← Real.sqrt_inv,
    ← Real.sqrt_mul (by positivity), one_div (Real.sqrt _), ← Real.sqrt_inv]
  congr 1
  have : (0 : ℝ) < 1 + 2 * c * v := by positivity
  field_simp
  ring

omit h3 in
/-- The Gaussian average of the characteristic function of the sum controls the probability of an
interval. -/
lemma measureReal_interval_le {k : ℕ} (a K : ℝ) (hK : 0 < K) :
    (Measure.pi fun _ : Fin k => ν).real {x | |∑ i, x i - a| ≤ K}
      ≤ 2 * ∫ t, ‖charFun ν t‖ ^ k ∂gaussianReal 0 (Real.toNNReal (1 / K ^ 2)) := by
  set v : ℝ≥0 := Real.toNNReal (1 / K ^ 2) with hv
  have hvc : (v : ℝ) = 1 / K ^ 2 := Real.coe_toNNReal _ (by positivity)
  set μ := Measure.pi fun _ : Fin k => ν with hμ
  set S : (Fin k → ℝ) → ℝ := fun x => ∑ i, x i - a with hS
  have hSm : Measurable S :=
    (Finset.measurable_sum _ fun i _ => measurable_pi_apply i).sub_const a
  set F : (Fin k → ℝ) → ℝ → ℂ := fun x t => cexp ((S x * t : ℝ) * I) with hF
  have hFi : Integrable (Function.uncurry F) (μ.prod (gaussianReal 0 v)) := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun p => ?_)
    · refine Measurable.aestronglyMeasurable ?_
      exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
        ((hSm.comp measurable_fst).mul measurable_snd)).mul_const I)
    · simp only [Function.uncurry, hF]
      rw [Complex.norm_exp_ofReal_mul_I]
  have hinner : ∀ x, ∫ t, F x t ∂gaussianReal 0 v
      = (Real.exp (-(S x ^ 2 / (2 * K ^ 2))) : ℂ) := by
    intro x
    have := charFun_gaussianReal (μ := 0) (v := v) (S x)
    rw [charFun_apply_real] at this
    have e : ∫ t, F x t ∂gaussianReal 0 v
        = ∫ t, cexp ((S x : ℂ) * (t : ℂ) * I) ∂gaussianReal 0 v := by
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp only [hF]
      push_cast
      ring_nf
    rw [e, this, Complex.ofReal_exp]
    congr 1
    have hvc' : (v : ℂ) = 1 / (K : ℂ) ^ 2 := by exact_mod_cast hvc
    push_cast
    rw [hvc']
    ring
  have houter : ∀ t, ‖∫ x, F x t ∂μ‖ = ‖charFun ν t‖ ^ k := by
    intro t
    have e : ∀ x, F x t = cexp ((-(a * t) : ℝ) * I) * ∏ i, cexp ((t : ℂ) * (x i : ℂ) * I) := by
      intro x
      change cexp ((((∑ i, x i - a) * t : ℝ) : ℂ) * I) = _
      rw [← Complex.exp_sum, ← Complex.exp_add]
      congr 1
      push_cast
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      ring
    simp_rw [e]
    rw [integral_const_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hμ,
      integral_fintype_prod_eq_prod (fun (_ : Fin k) (y : ℝ) => cexp ((t : ℂ) * (y : ℂ) * I)),
      Finset.prod_const, norm_pow, Finset.card_univ, Fintype.card_fin, charFun_apply_real]
  have hg : Integrable (fun x => Real.exp (-(S x ^ 2 / (2 * K ^ 2)))) μ := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun x => ?_)
    · exact (Real.measurable_exp.comp (((hSm.pow_const 2).div_const _).neg)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff, neg_nonpos]
      positivity
  have hswap := integral_integral_swap (μ := μ) (ν := gaussianReal 0 v) hFi
  simp_rw [hinner] at hswap
  rw [integral_complex_ofReal] at hswap
  have hbound : ∫ x, Real.exp (-(S x ^ 2 / (2 * K ^ 2))) ∂μ
      ≤ ∫ t, ‖charFun ν t‖ ^ k ∂gaussianReal 0 v := by
    have h0 : (0 : ℝ) ≤ ∫ x, Real.exp (-(S x ^ 2 / (2 * K ^ 2))) ∂μ :=
      integral_nonneg fun x => Real.exp_nonneg _
    have := congrArg (fun z : ℂ => ‖z‖) hswap
    simp only [Complex.norm_real, Real.norm_of_nonneg h0] at this
    rw [this]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    exact integral_congr_ae (ae_of_all _ houter)
  have hmk : Real.exp (-(1 / 2)) * μ.real {x | |S x| ≤ K}
      ≤ ∫ x, Real.exp (-(S x ^ 2 / (2 * K ^ 2))) ∂μ := by
    have hm : MeasurableSet {x | |S x| ≤ K} :=
      measurableSet_le (continuous_abs.measurable.comp hSm) measurable_const
    have h1 : ∫ x, Set.indicator {x | |S x| ≤ K} (fun _ => Real.exp (-(1 / 2))) x ∂μ
        ≤ ∫ x, Real.exp (-(S x ^ 2 / (2 * K ^ 2))) ∂μ := by
      refine integral_mono ((integrable_const _).indicator hm) hg fun x => ?_
      rw [Set.indicator_apply]
      split_ifs with hx
      swap
      · exact Real.exp_nonneg _
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      have hy2 : S x ^ 2 ≤ K ^ 2 := by
        have : |S x| ≤ K := hx
        exact sq_le_sq' (abs_le.1 this).1 (abs_le.1 this).2
      rw [div_le_iff₀ (by positivity)]
      linarith
    rw [integral_indicator_const _ hm, smul_eq_mul, mul_comm] at h1
    exact h1
  have hhalf : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2)) := by
    have := Real.add_one_le_exp (-(1 / 2 : ℝ))
    linarith
  have h0 : (0 : ℝ) ≤ μ.real {x | |S x| ≤ K} := measureReal_nonneg
  have := (mul_le_mul_of_nonneg_right hhalf h0).trans (hmk.trans hbound)
  change μ.real {x | |S x| ≤ K} ≤ _
  linarith

/-- **A sum of many independent terms does not concentrate.** -/
theorem small_ball_sum {k : ℕ} (hk : 0 < k) {m σ2 ρ : ℝ} (hm : m = ∫ x, x ∂ν)
    (hσ : σ2 = ∫ x, (x - m) ^ 2 ∂ν) (hρ : ρ = ∫ x, |x - m| ^ 3 ∂ν) (hσ0 : 0 < σ2) (hρ0 : 0 < ρ)
    (a K : ℝ) (hK : 0 < K) :
    (Measure.pi fun _ : Fin k => ν).real {x | |∑ i, x i - a| ≤ K}
      ≤ 2 * (Real.sqrt 2 * K / Real.sqrt (k * σ2) + (8 * ρ / (3 * σ2 * K)) ^ 2) := by
  refine (measureReal_interval_le ν a K hK).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  set v : ℝ≥0 := Real.toNNReal (1 / K ^ 2) with hv
  have hvc : (v : ℝ) = 1 / K ^ 2 := Real.coe_toNNReal _ (by positivity)
  have hv0 : v ≠ 0 := by
    have : (0 : ℝ) < v := by rw [hvc]; positivity
    exact_mod_cast this.ne'
  set T : ℝ := 3 * σ2 / (8 * ρ) with hT
  have hT0 : 0 < T := by positivity
  set c : ℝ := k * σ2 / 4 with hc
  have hc0 : 0 ≤ c := by positivity
  have hpt : ∀ t : ℝ, ‖charFun ν t‖ ^ k ≤ Real.exp (-(c * t ^ 2)) + t ^ 2 / T ^ 2 := by
    intro t
    have h1 : ‖charFun ν t‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one t)
    rcases le_or_gt |t| T with h | h
    · have ht : 8 * ρ * |t| ≤ 3 * σ2 := by
        rw [hT, le_div_iff₀ (by positivity)] at h
        linarith
      have hsq := norm_sq_charFun_le ν h3 hm hσ hρ ht
      have e : Real.exp (-(σ2 * t ^ 2 / 2)) = Real.exp (-(σ2 * t ^ 2 / 4)) ^ 2 := by
        rw [sq (Real.exp _), ← Real.exp_add]; ring_nf
      rw [e] at hsq
      have hle : ‖charFun ν t‖ ≤ Real.exp (-(σ2 * t ^ 2 / 4)) :=
        le_of_pow_le_pow_left₀ two_ne_zero (Real.exp_nonneg _) hsq
      have := pow_le_pow_left₀ (norm_nonneg _) hle k
      rw [← Real.exp_natCast_mul] at this
      have e2 : (k : ℝ) * -(σ2 * t ^ 2 / 4) = -(c * t ^ 2) := by rw [hc]; ring
      rw [e2] at this
      exact this.trans (le_add_of_nonneg_right (by positivity))
    · have h2 : 1 ≤ t ^ 2 / T ^ 2 := by
        rw [one_le_div (by positivity), ← sq_abs t]
        exact pow_le_pow_left₀ hT0.le h.le 2
      exact h1.trans (h2.trans (le_add_of_nonneg_left (Real.exp_nonneg _)))
  have hi1 : Integrable (fun t => Real.exp (-(c * t ^ 2))) (gaussianReal 0 v) := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff, neg_nonpos]
    positivity
  have hi2 : Integrable (fun t : ℝ => t ^ 2 / T ^ 2) (gaussianReal 0 v) := by
    have : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 v) := memLp_id_gaussianReal' 2 (by simp)
    exact this.integrable_sq.div_const _
  have hi0 : Integrable (fun t => ‖charFun ν t‖ ^ k) (gaussianReal 0 v) := by
    refine Integrable.of_bound
      ((continuous_charFun.norm.pow k).aestronglyMeasurable) 1 (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one t)
  refine (integral_mono hi0 (hi1.add hi2) hpt).trans ?_
  rw [integral_add' hi1 hi2, integral_exp_neg_sq_gaussian v hv0 hc0, integral_div]
  have hsecond : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 v = v := by
    have h := variance_id_gaussianReal (μ := 0) (v := v)
    rw [variance_of_integral_eq_zero aemeasurable_id (by simp)] at h
    simpa using h
  rw [hsecond]
  refine add_le_add ?_ (le_of_eq ?_)
  · have hks : (0 : ℝ) < k * σ2 := by
      have : (0 : ℝ) < k := by exact_mod_cast hk
      positivity
    have h2 : (0 : ℝ) < 1 + 2 * c * v := by positivity
    rw [div_le_div_iff₀ (Real.sqrt_pos.2 h2) (Real.sqrt_pos.2 hks), one_mul]
    have e : Real.sqrt 2 * K * Real.sqrt (1 + 2 * c * v)
        = Real.sqrt (2 * K ^ 2 * (1 + 2 * c * v)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq hK.le]
    rw [e]
    refine Real.sqrt_le_sqrt ?_
    have : 2 * K ^ 2 * (1 + 2 * c * v) = 2 * K ^ 2 + k * σ2 := by
      rw [hvc, hc]; field_simp; ring
    rw [this]
    nlinarith [sq_nonneg K]
  · rw [hvc, hT]
    field_simp
    try ring

end SmallBall
end ProximityRoutesKPZ
