/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The contour integrals of `exp (t w³/3 + x w² - u w)`

`S t x u = 1/2π ∫ exp (t w³/3 + x w² - u w) ds` on the line `w = η + i s`, for any `η` with
`t η + x > 0`: the integral does not depend on `η`. For `t = 1`, `x = 0` this is the Airy function,
for `t = 0` the heat kernel, and in general the kernel of `exp (x ∂² - t ∂³/3)` of Matetski,
Quastel and Remenik.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Complex
open scoped Topology Real

namespace FiniteRangeExclusion.Airy

/-- The exponent. -/
noncomputable def phase (t x u : ℝ) (w : ℂ) : ℂ := t * w ^ 3 / 3 + x * w ^ 2 - u * w

/-- The derivative of the exponent. -/
noncomputable def dphase (t x u : ℝ) (w : ℂ) : ℂ := t * w ^ 2 + 2 * x * w - u

/-- The integrand on the line `Re w = η`. -/
noncomputable def integrand (t x u η s : ℝ) : ℂ := exp (phase t x u (η + s * I))

/-- The integral over the line `Re w = η`. -/
noncomputable def lineInt (t x u η : ℝ) : ℂ := ∫ s : ℝ, integrand t x u η s

theorem hasDerivAt_phase (t x u : ℝ) (w : ℂ) :
    HasDerivAt (phase t x u) (dphase t x u w) w := by
  have h := (((hasDerivAt_pow 3 w).const_mul (t : ℂ)).div_const 3).add
    ((hasDerivAt_pow 2 w).const_mul (x : ℂ)) |>.sub ((hasDerivAt_id w).const_mul (u : ℂ))
  refine h.congr_deriv ?_
  unfold dphase
  push_cast
  ring

theorem re_phase (t x u η s : ℝ) :
    (phase t x u (η + s * I)).re
      = -(t * η + x) * s ^ 2 + (t * η ^ 3 / 3 + x * η ^ 2 - u * η) := by
  have : phase t x u (η + s * I)
      = ((-(t * η + x) * s ^ 2 + (t * η ^ 3 / 3 + x * η ^ 2 - u * η) : ℝ) : ℂ)
        + ((t * η ^ 2 * s - t * s ^ 3 / 3 + 2 * x * η * s - u * s : ℝ) : ℂ) * I := by
    unfold phase
    push_cast
    linear_combination ((t : ℂ) * η * s ^ 2 + (t : ℂ) * s ^ 3 * I / 3 + (x : ℂ) * s ^ 2) * I_sq
  rw [this, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]

theorem norm_integrand (t x u η s : ℝ) :
    ‖integrand t x u η s‖ = Real.exp (t * η ^ 3 / 3 + x * η ^ 2 - u * η)
      * Real.exp (-(t * η + x) * s ^ 2) := by
  rw [integrand, norm_exp, re_phase, add_comm, Real.exp_add]

theorem continuous_integrand (t x u η : ℝ) : Continuous (integrand t x u η) := by
  unfold integrand phase
  fun_prop

theorem integrable_integrand {t x u η : ℝ} (h : 0 < t * η + x) :
    Integrable (integrand t x u η) := by
  refine ((integrable_exp_neg_mul_sq h).const_mul
    (Real.exp (t * η ^ 3 / 3 + x * η ^ 2 - u * η))).mono'
    (continuous_integrand t x u η).aestronglyMeasurable (ae_of_all _ fun s => ?_)
  rw [norm_integrand]

theorem norm_lineInt_le {t x u η : ℝ} (h : 0 < t * η + x) :
    ‖lineInt t x u η‖ ≤ Real.exp (t * η ^ 3 / 3 + x * η ^ 2 - u * η)
      * Real.sqrt (π / (t * η + x)) := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_integrand]
  rw [integral_const_mul, integral_gaussian]

theorem integrable_one_add_sq_mul_exp {c : ℝ} (hc : 0 < c) :
    Integrable fun s : ℝ => (1 + s ^ 2) * Real.exp (-c * s ^ 2) := by
  refine ((integrable_exp_neg_mul_sq (half_pos hc)).const_mul (1 + 2 / c)).mono'
    (by fun_prop) (ae_of_all _ fun s => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : Real.exp (-c * s ^ 2)
      = Real.exp (-(c / 2) * s ^ 2) * Real.exp (-(c / 2) * s ^ 2) := by
    rw [← Real.exp_add]
    ring_nf
  have h2 : s ^ 2 * Real.exp (-(c / 2) * s ^ 2) ≤ 2 / c := by
    have h3 : c / 2 * s ^ 2 ≤ Real.exp (c / 2 * s ^ 2) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),
      div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  have h4 : Real.exp (-(c / 2) * s ^ 2) ≤ 1 := by
    refine Real.exp_le_one_iff.2 ?_
    have : 0 ≤ c / 2 * s ^ 2 := by positivity
    linarith
  rw [h1]
  have h5 := Real.exp_pos (-(c / 2) * s ^ 2)
  calc (1 + s ^ 2) * (Real.exp (-(c / 2) * s ^ 2) * Real.exp (-(c / 2) * s ^ 2))
      = (Real.exp (-(c / 2) * s ^ 2) + s ^ 2 * Real.exp (-(c / 2) * s ^ 2))
          * Real.exp (-(c / 2) * s ^ 2) := by ring
    _ ≤ (1 + 2 / c) * Real.exp (-(c / 2) * s ^ 2) := by gcongr

theorem norm_dphase_le (t x u : ℝ) {η s M : ℝ} (hη : |η| ≤ M) :
    ‖dphase t x u (η + s * I)‖
      ≤ (|t| * (2 * M ^ 2 + 2) + 2 * |x| * (M + 1) + |u|) * (1 + s ^ 2) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans hη
  have hw : ‖(η : ℂ) + s * I‖ ≤ M + |s| := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    gcongr
  have hs : |s| ≤ 1 + s ^ 2 := by
    rcases abs_cases s with ⟨h, _⟩ | ⟨h, _⟩ <;> nlinarith [sq_nonneg (s - 1), sq_nonneg (s + 1)]
  have h2 : ‖(η : ℂ) + s * I‖ ^ 2 ≤ (2 * M ^ 2 + 2) * (1 + s ^ 2) := by
    have h3 : ‖(η : ℂ) + s * I‖ ^ 2 ≤ (M + |s|) ^ 2 := by gcongr
    have h4 : |s| ^ 2 = s ^ 2 := sq_abs s
    nlinarith [sq_nonneg (M - |s|), sq_nonneg s, sq_nonneg M, mul_nonneg (sq_nonneg M) (sq_nonneg s)]
  have h1 : ‖(η : ℂ) + s * I‖ ≤ (M + 1) * (1 + s ^ 2) := by
    refine hw.trans ?_
    nlinarith [mul_nonneg hM (sq_nonneg s)]
  have h0 : 1 ≤ 1 + s ^ 2 := le_add_of_nonneg_right (sq_nonneg s)
  have hu : |u| ≤ |u| * (1 + s ^ 2) := le_mul_of_one_le_right (abs_nonneg u) h0
  unfold dphase
  refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_real, norm_real, norm_real, Complex.norm_two,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, add_mul, add_mul]
  refine add_le_add (add_le_add ?_ ?_) hu
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg t)
  · rw [mul_assoc (2 * |x|)]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- A Gaussian bound for the integrand and a polynomial one for `dphase`, uniformly in a
compact interval of lines. -/
theorem norm_integrand_le {t x u η s c M : ℝ} (hc : c ≤ t * η + x) (hη : |η| ≤ M) :
    ‖integrand t x u η s‖
      ≤ Real.exp (|t| * M ^ 3 / 3 + |x| * M ^ 2 + |u| * M) * Real.exp (-c * s ^ 2) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans hη
  rw [norm_integrand]
  refine mul_le_mul (Real.exp_le_exp.2 ?_) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    (Real.exp_pos _).le
  · have h3 : t * η ^ 3 ≤ |t| * M ^ 3 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_pow]
      gcongr
    have h2 : x * η ^ 2 ≤ |x| * M ^ 2 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_pow]
      gcongr
    have h1 : -(u * η) ≤ |u| * M := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul]
      gcongr
    linarith
  · exact mul_le_mul_of_nonneg_right (neg_le_neg hc) (sq_nonneg s)

/-- The derivative in `η` of the integral over the line is zero. -/
theorem hasDerivAt_lineInt {t x u η : ℝ} (h : 0 < t * η + x) :
    HasDerivAt (lineInt t x u) 0 η := by
  set c : ℝ := (t * η + x) / 2 with hc
  have hc0 : 0 < c := by positivity
  have hopen : ∀ᶠ y in 𝓝 η, c < t * y + x := by
    have : Continuous fun y : ℝ => t * y + x := by fun_prop
    exact this.continuousAt.eventually (eventually_gt_nhds (by linarith : c < t * η + x))
  set V : Set ℝ := {y | c < t * y + x} ∩ Metric.ball η 1 with hV
  have hVmem : V ∈ 𝓝 η := Filter.inter_mem hopen (Metric.ball_mem_nhds η one_pos)
  set M : ℝ := |η| + 1
  have hM : ∀ y ∈ V, |y| ≤ M := by
    intro y hy
    have h1 : |y - η| < 1 := by simpa [Real.dist_eq] using hy.2
    have h2 := abs_sub_abs_le_abs_sub y η
    change |y| ≤ |η| + 1
    linarith
  let F' : ℝ → ℝ → ℂ := fun y s => integrand t x u y s * dphase t x u (y + s * I)
  set K : ℝ := |t| * (2 * M ^ 2 + 2) + 2 * |x| * (M + 1) + |u| with hK
  set B : ℝ := Real.exp (|t| * M ^ 3 / 3 + |x| * M ^ 2 + |u| * M) with hB
  have hF'c : ∀ y, Continuous (F' y) := by
    intro y
    refine (continuous_integrand t x u y).mul ?_
    unfold dphase
    fun_prop
  have hbound : ∀ y ∈ V, ∀ s, ‖F' y s‖ ≤ B * K * ((1 + s ^ 2) * Real.exp (-c * s ^ 2)) := by
    intro y hy s
    rw [norm_mul]
    refine (mul_le_mul (norm_integrand_le hy.1.le (hM y hy)) (norm_dphase_le t x u (hM y hy))
      (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [← hB, ← hK]
    ring
  have hdom := (integrable_one_add_sq_mul_exp hc0).const_mul (B * K)
  have hdiff : ∀ y s, HasDerivAt (fun y => integrand t x u y s) (F' y s) y := by
    intro y s
    have h1 : HasDerivAt (fun z : ℂ => exp (phase t x u (z + s * I)))
        (exp (phase t x u (y + s * I)) * dphase t x u (y + s * I)) y :=
      ((hasDerivAt_phase t x u _).comp_add_const (y : ℂ) (s * I)).cexp
    exact h1.comp_ofReal
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := η) (s := V)
    (F := fun y s => integrand t x u y s) (F' := F') hVmem
    (Eventually.of_forall fun y => (continuous_integrand t x u y).aestronglyMeasurable)
    (integrable_integrand h) (hF'c η).aestronglyMeasurable
    (ae_of_all _ fun s y hy => hbound y hy s) hdom
    (ae_of_all _ fun s y _ => hdiff y s)
  have hzero : ∫ s, F' η s = 0 := by
    have hds : ∀ s : ℝ, HasDerivAt (fun s : ℝ => integrand t x u η s) (F' η s * I) s := by
      intro s
      have h0 : HasDerivAt (fun z : ℂ => (η : ℂ) + z * I) I (s : ℂ) := by
        simpa using ((hasDerivAt_id (s : ℂ)).mul_const I).const_add (η : ℂ)
      have h1 := ((hasDerivAt_phase t x u _).comp (s : ℂ) h0).cexp
      refine h1.comp_ofReal.congr_deriv ?_
      simp only [F', integrand, Function.comp_apply]
      ring
    have hint := integral_eq_zero_of_hasDerivAt_of_integrable hds (key.1.mul_const I)
      (integrable_integrand h)
    rw [integral_mul_const] at hint
    exact (mul_eq_zero.1 hint).resolve_right I_ne_zero
  exact key.2.congr_deriv hzero

/-- The integral does not depend on the line. -/
theorem lineInt_eq {t x u η η' : ℝ} (h : 0 < t * η + x) (h' : 0 < t * η' + x) :
    lineInt t x u η = lineInt t x u η' := by
  set U : Set ℝ := {y | 0 < t * y + x} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have hUc : Convex ℝ U := by
    intro a ha b hb p q hp hq hpq
    simp only [hU, Set.mem_setOf_eq, smul_eq_mul] at ha hb ⊢
    have e : t * (p * a + q * b) + x = p * (t * a + x) + q * (t * b + x) := by
      have : x = p * x + q * x := by rw [← add_mul, hpq, one_mul]
      linear_combination this
    rw [e]
    rcases eq_or_lt_of_le hp with rfl | hp'
    · have : q = 1 := by linarith
      simpa [this] using hb
    · exact add_pos_of_pos_of_nonneg (mul_pos hp' ha) (mul_nonneg hq hb.le)
  exact hUo.is_const_of_deriv_eq_zero hUc.isPreconnected
    (fun y hy => (hasDerivAt_lineInt hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hasDerivAt_lineInt hy).deriv) h h'

/-- A line that is admissible whenever `0 < t`, or `t = 0 < x`. -/
noncomputable def line (t x : ℝ) : ℝ := if t = 0 then 0 else |x| / t + 1

theorem line_mem {t x : ℝ} (ht : 0 ≤ t) (h : 0 < t ∨ 0 < x) : 0 < t * line t x + x := by
  unfold line
  split_ifs with h0
  · subst h0
    simpa using h.resolve_left (lt_irrefl _)
  · have e : t * (|x| / t + 1) + x = |x| + x + t := by
      field_simp
      ring
    rw [e]
    have := neg_le_abs x
    have : 0 < t := lt_of_le_of_ne ht (Ne.symm h0)
    linarith

/-- The kernel `S t x u`. -/
noncomputable def S (t x u : ℝ) : ℝ := (lineInt t x u (line t x)).re / (2 * π)

theorem S_eq {t x u η : ℝ} (ht : 0 ≤ t) (h : 0 < t ∨ 0 < x) (hη : 0 < t * η + x) :
    S t x u = (lineInt t x u η).re / (2 * π) := by
  rw [S, lineInt_eq (line_mem ht h) hη]

/-- The bound from the line `Re w = η`. -/
theorem abs_S_le {t x u η : ℝ} (ht : 0 ≤ t) (h : 0 < t ∨ 0 < x) (hη : 0 < t * η + x) :
    |S t x u| ≤ Real.exp (t * η ^ 3 / 3 + x * η ^ 2 - u * η)
      * Real.sqrt (π / (t * η + x)) / (2 * π) := by
  rw [S_eq ht h hη, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * π)]
  gcongr
  exact (abs_re_le_norm _).trans (norm_lineInt_le hη)

/-- `S t` is continuous in the two variables, for `t > 0`. -/
theorem continuous_S {t : ℝ} (ht : 0 < t) : Continuous fun q : ℝ × ℝ => S t q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun q₀ => ?_
  set η : ℝ := (|q₀.1| + 2) / t with hη
  have htη : t * η = |q₀.1| + 2 := by
    rw [hη]
    field_simp
  have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 q₀, 1 ≤ t * η + q.1 ∧ |q.1| ≤ |q₀.1| + 1 ∧
      |q.2| ≤ |q₀.2| + 1 := by
    have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 q₀, dist q q₀ < 1 := Metric.ball_mem_nhds _ one_pos
    filter_upwards [h1] with q hq
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hq
    have a1 := abs_sub_abs_le_abs_sub q.1 q₀.1
    have a2 := abs_sub_abs_le_abs_sub q.2 q₀.2
    have a3 := (abs_lt.1 hq.1).1
    have a4 := neg_abs_le q₀.1
    exact ⟨by linarith, by linarith [hq.1], by linarith [hq.2]⟩
  have hc : ContinuousAt (fun q : ℝ × ℝ => lineInt t q.1 q.2 η) q₀ := by
    refine continuousAt_of_dominated (bound := fun s => Real.exp (|t| * |η| ^ 3 / 3
      + (|q₀.1| + 1) * |η| ^ 2 + (|q₀.2| + 1) * |η|) * Real.exp (-1 * s ^ 2))
      (.of_forall fun q => (continuous_integrand t q.1 q.2 η).aestronglyMeasurable) ?_
      ((integrable_exp_neg_mul_sq one_pos).const_mul _) (ae_of_all _ fun s => ?_)
    · filter_upwards [hev] with q hq
      refine ae_of_all _ fun s => (norm_integrand_le hq.1 le_rfl).trans ?_
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Real.exp_nonneg _)
      have b1 := mul_le_mul_of_nonneg_right hq.2.1 (sq_nonneg |η|)
      have b2 := mul_le_mul_of_nonneg_right hq.2.2 (abs_nonneg η)
      linarith
    · unfold integrand phase
      fun_prop
  have hS : ContinuousAt (fun q : ℝ × ℝ => (lineInt t q.1 q.2 η).re / (2 * π)) q₀ :=
    (Complex.continuous_re.continuousAt.comp hc).div_const _
  refine hS.congr (hev.mono fun q hq => ?_)
  exact (S_eq ht.le (Or.inl ht) (lt_of_lt_of_le one_pos hq.1)).symm


end FiniteRangeExclusion.Airy
