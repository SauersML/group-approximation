/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

set_option autoImplicit false

/-!
# The derivative of an integral along a curve in `L ^ r`

Let `f` be a differentiable function on a normed space with `f 0 = 0` and
`‖f' e‖ ≤ C ‖e‖ ^ (r - 1)`. If `β` is a curve in `L ^ r` with the derivative `k` at `t`, then
`∫ f (β τ y)` has the derivative
`∫ f' (β t y) (k y)` at `t` (`IsGrowth.hasDerivAt_integral`). Along a line this is dominated
convergence, and the integral of `f` is a locally Lipschitz function on `L ^ r`.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory Topology

noncomputable section

namespace HyperbolicLatticeCouplings.Lib.Taut.Lr

/-! ### Powers of numbers -/

section Numbers

variable {r a b l : ℝ}

theorem rpow_sub_one_mul_self (ha : 0 ≤ a) (hr : 0 < r) : a ^ (r - 1) * a = a ^ r := by
  have h : r - 1 + 1 ≠ 0 := by
    rw [sub_add_cancel]
    exact hr.ne'
  rw [← Real.rpow_add_one' ha h, sub_add_cancel]

/-- Young's inequality with a parameter, with a bad constant. -/
theorem rpow_mul_le (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 < l) (hr : 1 ≤ r) :
    a ^ (r - 1) * b ≤ l * (a ^ r + (b / l) ^ r) := by
  have h0 : 0 < r := one_pos.trans_le hr
  have hc : 0 ≤ b / l := div_nonneg hb hl.le
  rcases le_total b (l * a) with h | h
  · calc a ^ (r - 1) * b ≤ a ^ (r - 1) * (l * a) :=
          mul_le_mul_of_nonneg_left h (Real.rpow_nonneg ha _)
      _ = l * a ^ r := by
          rw [← rpow_sub_one_mul_self ha h0]
          ring
      _ ≤ l * (a ^ r + (b / l) ^ r) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hc r)) hl.le
  · have h1 : a ≤ b / l := (le_div_iff₀' hl).2 h
    have h2 : l * (b / l) = b := by field_simp
    calc a ^ (r - 1) * b ≤ (b / l) ^ (r - 1) * b :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha h1 (sub_nonneg.2 hr)) hb
      _ = l * (b / l) ^ r := by
          rw [← rpow_sub_one_mul_self hc h0, mul_left_comm, h2]
      _ ≤ l * (a ^ r + (b / l) ^ r) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg ha r)) hl.le

theorem add_rpow_le_two_mul (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    (a + b) ^ r ≤ 2 ^ r * (a ^ r + b ^ r) := by
  have h2 : (0 : ℝ) ≤ 2 ^ r := Real.rpow_nonneg two_pos.le r
  rcases le_total a b with h | h
  · calc (a + b) ^ r ≤ (2 * b) ^ r := Real.rpow_le_rpow (add_nonneg ha hb) (by linarith) hr
      _ = 2 ^ r * b ^ r := Real.mul_rpow two_pos.le hb
      _ ≤ 2 ^ r * (a ^ r + b ^ r) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg ha r)) h2
  · calc (a + b) ^ r ≤ (2 * a) ^ r := Real.rpow_le_rpow (add_nonneg ha hb) (by linarith) hr
      _ = 2 ^ r * a ^ r := Real.mul_rpow two_pos.le ha
      _ ≤ 2 ^ r * (a ^ r + b ^ r) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hb r)) h2

end Numbers

/-! ### The norm of `L ^ r` as an integral -/

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {E : Type*} [NormedAddCommGroup E] {r : ℝ}

theorem ofReal_ne_zero (hr : 0 < r) : ENNReal.ofReal r ≠ 0 := by
  rw [Ne, ENNReal.ofReal_eq_zero, not_le]
  exact hr

theorem integrable_norm_rpow (hr : 0 < r) (u : Lp E (ENNReal.ofReal r) μ) :
    Integrable (fun y => ‖u y‖ ^ r) μ := by
  have h := (Lp.memLp u).integrable_norm_rpow (ofReal_ne_zero hr) ENNReal.ofReal_ne_top
  rwa [ENNReal.toReal_ofReal hr.le] at h

theorem norm_rpow_eq (hr : 0 < r) (u : Lp E (ENNReal.ofReal r) μ) :
    ‖u‖ ^ r = ∫ y, ‖u y‖ ^ r ∂μ := by
  have h1 : 0 ≤ ∫ y, ‖u y‖ ^ r ∂μ := integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) r
  rw [Lp.norm_def, (Lp.memLp u).eLpNorm_eq_integral_rpow_norm (ofReal_ne_zero hr)
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr.le,
    ENNReal.toReal_ofReal (Real.rpow_nonneg h1 _), Real.rpow_inv_rpow h1 hr.ne']

theorem integrable_add_rpow (hr : 0 < r) (u v : Lp E (ENNReal.ofReal r) μ) :
    Integrable (fun y => (‖u y‖ + ‖v y‖) ^ r) μ := by
  have h := ((Lp.memLp u).norm.add (Lp.memLp v).norm).integrable_norm_rpow (ofReal_ne_zero hr)
    ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hr.le] at h
  refine h.congr (ae_of_all μ fun y => ?_)
  change ‖‖u y‖ + ‖v y‖‖ ^ r = (‖u y‖ + ‖v y‖) ^ r
  rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]

theorem integral_add_rpow_le [Fact (1 ≤ ENNReal.ofReal r)] (hr : 0 < r) {R : ℝ}
    {u v : Lp E (ENNReal.ofReal r) μ} (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ∫ y, (‖u y‖ + ‖v y‖) ^ r ∂μ ≤ 2 ^ r * (R ^ r + R ^ r) := by
  have iu := integrable_norm_rpow hr u
  have iv := integrable_norm_rpow hr v
  calc ∫ y, (‖u y‖ + ‖v y‖) ^ r ∂μ ≤ ∫ y, 2 ^ r * (‖u y‖ ^ r + ‖v y‖ ^ r) ∂μ :=
        integral_mono (integrable_add_rpow hr u v) ((iu.add iv).const_mul _) fun y =>
          add_rpow_le_two_mul (norm_nonneg _) (norm_nonneg _) hr.le
    _ = 2 ^ r * (‖u‖ ^ r + ‖v‖ ^ r) := by
        rw [integral_const_mul, integral_add iu iv, norm_rpow_eq hr u, norm_rpow_eq hr v]
    _ ≤ 2 ^ r * (R ^ r + R ^ r) :=
        mul_le_mul_of_nonneg_left (add_le_add (Real.rpow_le_rpow (norm_nonneg _) hu hr.le)
          (Real.rpow_le_rpow (norm_nonneg _) hv hr.le)) (Real.rpow_nonneg two_pos.le r)

/-- An integral of a function that is bounded by the difference of two elements of `L ^ r` and a
power of their norms. -/
theorem abs_integral_le_of_growth [Fact (1 ≤ ENNReal.ofReal r)] (hr : 1 ≤ r) {R C : ℝ} (hC : 0 ≤ C)
    (u v : Lp E (ENNReal.ofReal r) μ) (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) {g : Y → ℝ}
    (hg : ∀ᵐ y ∂μ, |g y| ≤ C * ((‖u y‖ + ‖v y‖) ^ (r - 1) * ‖u y - v y‖)) :
    |∫ y, g y ∂μ| ≤ C * (2 ^ r * (R ^ r + R ^ r) + 1) * ‖u - v‖ := by
  rcases eq_or_ne u v with rfl | h
  · have h1 : g =ᵐ[μ] 0 := by
      filter_upwards [hg] with y hy
      rw [sub_self, norm_zero, mul_zero, mul_zero] at hy
      exact abs_eq_zero.1 (le_antisymm hy (abs_nonneg _))
    rw [integral_eq_zero_of_ae h1, sub_self, abs_zero, norm_zero, mul_zero]
  have hl : 0 < ‖u - v‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
  have h0 : 0 < r := one_pos.trans_le hr
  have h1 : ∀ᵐ y ∂μ, ‖g y‖ ≤
      C * (‖u - v‖ * ((‖u y‖ + ‖v y‖) ^ r + (‖(u - v) y‖ / ‖u - v‖) ^ r)) := by
    filter_upwards [Lp.coeFn_sub u v, hg] with y hy hy'
    rw [hy]
    exact hy'.trans (mul_le_mul_of_nonneg_left
      (rpow_mul_le (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _) hl hr) hC)
  have h2 : Integrable (fun y => (‖(u - v) y‖ / ‖u - v‖) ^ r) μ :=
    ((integrable_norm_rpow h0 (u - v)).div_const (‖u - v‖ ^ r)).congr (ae_of_all μ fun y =>
      (Real.div_rpow (norm_nonneg _) (norm_nonneg _) r).symm)
  have h3 : ∫ y, (‖(u - v) y‖ / ‖u - v‖) ^ r ∂μ = 1 := by
    have h4 : ∀ y, (‖(u - v) y‖ / ‖u - v‖) ^ r = ‖(u - v) y‖ ^ r / ‖u - v‖ ^ r := fun y =>
      Real.div_rpow (norm_nonneg _) (norm_nonneg _) r
    simp only [h4]
    rw [integral_div, ← norm_rpow_eq h0, div_self (Real.rpow_pos_of_pos hl r).ne']
  have h4 := integrable_add_rpow h0 u v
  have h5 := integral_add_rpow_le h0 hu hv
  have h6 : Integrable (fun y =>
      C * (‖u - v‖ * ((‖u y‖ + ‖v y‖) ^ r + (‖(u - v) y‖ / ‖u - v‖) ^ r))) μ :=
    ((h4.add h2).const_mul _).const_mul C
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le h6 h1).trans ?_
  rw [integral_const_mul, integral_const_mul, integral_add h4 h2, h3]
  calc C * (‖u - v‖ * (∫ y, (‖u y‖ + ‖v y‖) ^ r ∂μ + 1))
      ≤ C * (‖u - v‖ * (2 ^ r * (R ^ r + R ^ r) + 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add h5 le_rfl) hl.le) hC
    _ = C * (2 ^ r * (R ^ r + R ^ r) + 1) * ‖u - v‖ := by ring

/-! ### Functions with a derivative of order `r - 1` -/

variable [NormedSpace ℝ E] {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {C : ℝ}

/-- `f` is differentiable with `f 0 = 0` and `‖f' e‖ ≤ C ‖e‖ ^ (r - 1)`. -/
structure IsGrowth (f : E → ℝ) (f' : E → E →L[ℝ] ℝ) (C r : ℝ) : Prop where
  nonneg : 0 ≤ C
  hasFDerivAt : ∀ e, HasFDerivAt f (f' e) e
  norm_le : ∀ e, ‖f' e‖ ≤ C * ‖e‖ ^ (r - 1)
  map_zero : f 0 = 0

namespace IsGrowth

variable (hf : IsGrowth f f' C r)
include hf

theorem continuous : Continuous f :=
  continuous_iff_continuousAt.2 fun e => (hf.hasFDerivAt e).continuousAt

theorem abs_sub_le (hr : 1 ≤ r) (p q : E) :
    |f p - f q| ≤ C * ((‖p‖ + ‖q‖) ^ (r - 1) * ‖p - q‖) := by
  have h := (convex_closedBall (0 : E) (‖p‖ + ‖q‖)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := f) (f' := f') (C := C * (‖p‖ + ‖q‖) ^ (r - 1)) (x := q) (y := p)
    (fun x _ => (hf.hasFDerivAt x).hasFDerivWithinAt)
    (fun x hx => (hf.norm_le x).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg x)
      (mem_closedBall_zero_iff.1 hx) (sub_nonneg.2 hr)) hf.nonneg))
    (mem_closedBall_zero_iff.2 (le_add_of_nonneg_left (norm_nonneg p)))
    (mem_closedBall_zero_iff.2 (le_add_of_nonneg_right (norm_nonneg q)))
  rw [← mul_assoc]
  exact h

theorem integrable_comp (hr : 1 ≤ r) (u : Lp E (ENNReal.ofReal r) μ) :
    Integrable (fun y => f (u y)) μ := by
  have h0 : 0 < r := one_pos.trans_le hr
  refine ((integrable_norm_rpow h0 u).const_mul C).mono'
    (hf.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)) (ae_of_all μ fun y => ?_)
  have h := hf.abs_sub_le hr (u y) 0
  rw [hf.map_zero, sub_zero, sub_zero, norm_zero, add_zero,
    rpow_sub_one_mul_self (norm_nonneg _) h0] at h
  exact h

/-- The integral of `f` is Lipschitz on every ball. -/
theorem abs_integral_sub_le [Fact (1 ≤ ENNReal.ofReal r)] (hr : 1 ≤ r) {R : ℝ}
    (u v : Lp E (ENNReal.ofReal r) μ) (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    |∫ y, f (u y) ∂μ - ∫ y, f (v y) ∂μ| ≤
      C * (2 ^ r * (R ^ r + R ^ r) + 1) * ‖u - v‖ := by
  rw [← integral_sub (hf.integrable_comp hr u) (hf.integrable_comp hr v)]
  exact abs_integral_le_of_growth hr hf.nonneg u v hu hv
    (ae_of_all μ fun y => hf.abs_sub_le hr (u y) (v y))

theorem continuous_integral [Fact (1 ≤ ENNReal.ofReal r)] (hr : 1 ≤ r) :
    Continuous fun u : Lp E (ENNReal.ofReal r) μ => ∫ y, f (u y) ∂μ := by
  refine continuous_iff_continuousAt.2 fun u => continuousAt_of_locally_lipschitz one_pos
    (C * (2 ^ r * ((‖u‖ + 1) ^ r + (‖u‖ + 1) ^ r) + 1)) fun v hv => ?_
  rw [dist_eq_norm] at hv
  rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs]
  have h : ‖v‖ ≤ ‖u‖ + 1 := by
    have h1 := norm_add_le (v - u) u
    rw [sub_add_cancel] at h1
    linarith
  exact hf.abs_integral_sub_le hr v u h (le_add_of_nonneg_right zero_le_one)

theorem hasDerivAt_add_smul (p k : E) (τ : ℝ) :
    HasDerivAt (fun τ : ℝ => f (p + τ • k)) (f' (p + τ • k) k) τ := by
  have h1 : HasDerivAt (fun τ : ℝ => p + τ • k) k τ := by
    have h2 := ((hasDerivAt_id' τ).smul_const k).const_add p
    rwa [one_smul] at h2
  exact (hf.hasFDerivAt _).comp_hasDerivAt τ h1

theorem norm_deriv_le (hr : 1 ≤ r) {p q k : E} (h : ‖q‖ ≤ ‖p‖ + ‖k‖) :
    ‖f' q k‖ ≤ C * (‖p‖ + ‖k‖) ^ r := by
  have h2 : 0 ≤ ‖p‖ + ‖k‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  calc ‖f' q k‖ ≤ ‖f' q‖ * ‖k‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ C * (‖p‖ + ‖k‖) ^ (r - 1) * (‖p‖ + ‖k‖) :=
        mul_le_mul ((hf.norm_le _).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) h (sub_nonneg.2 hr)) hf.nonneg))
          (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _)
          (mul_nonneg hf.nonneg (Real.rpow_nonneg h2 _))
    _ = C * (‖p‖ + ‖k‖) ^ r := by rw [mul_assoc, rpow_sub_one_mul_self h2 (one_pos.trans_le hr)]

theorem aestronglyMeasurable_deriv {u k : Y → E} (hu : AEStronglyMeasurable u μ)
    (hk : AEStronglyMeasurable k μ) : AEStronglyMeasurable (fun y => f' (u y) (k y)) μ := by
  have hm : ∀ τ : ℝ, AEStronglyMeasurable (fun y => f (u y + τ • k y)) μ := fun τ =>
    hf.continuous.comp_aestronglyMeasurable (hu.add (hk.const_smul τ))
  have h : AEStronglyMeasurable (fun y => f' (u y + (0 : ℝ) • k y) (k y)) μ :=
    aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0 : ℝ))
      (f := fun (τ : ℝ) y => τ⁻¹ • (f (u y + (0 + τ) • k y) - f (u y + (0 : ℝ) • k y)))
      (fun τ => ((hm (0 + τ)).sub (hm 0)).const_smul τ⁻¹)
      (ae_of_all μ fun y => hasDerivAt_iff_tendsto_slope_zero.1
        (hf.hasDerivAt_add_smul (u y) (k y) 0))
  simp only [zero_smul, add_zero] at h
  exact h

theorem integrable_deriv (hr : 1 ≤ r) (u k : Lp E (ENNReal.ofReal r) μ) :
    Integrable (fun y => f' (u y) (k y)) μ :=
  ((integrable_add_rpow (one_pos.trans_le hr) u k).const_mul C).mono'
    (hf.aestronglyMeasurable_deriv (Lp.aestronglyMeasurable u) (Lp.aestronglyMeasurable k))
    (ae_of_all μ fun _ => hf.norm_deriv_le hr (le_add_of_nonneg_right (norm_nonneg _)))

theorem norm_integral_deriv_le [Fact (1 ≤ ENNReal.ofReal r)] (hr : 1 ≤ r) {R : ℝ}
    {u k : Lp E (ENNReal.ofReal r) μ} (hu : ‖u‖ ≤ R) (hk : ‖k‖ ≤ R) :
    ‖∫ y, f' (u y) (k y) ∂μ‖ ≤ C * (2 ^ r * (R ^ r + R ^ r)) := by
  have h0 : 0 < r := one_pos.trans_le hr
  refine (norm_integral_le_of_norm_le ((integrable_add_rpow h0 u k).const_mul C)
    (ae_of_all μ fun _ => hf.norm_deriv_le hr (le_add_of_nonneg_right (norm_nonneg _)))).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_add_rpow_le h0 hu hk) hf.nonneg

/-- The derivative along a line. -/
theorem hasDerivAt_line (hr : 1 ≤ r) (u k : Lp E (ENNReal.ofReal r) μ) :
    HasDerivAt (fun τ : ℝ => ∫ y, f (u y + τ • k y) ∂μ) (∫ y, f' (u y) (k y) ∂μ) 0 := by
  have h0 : 0 < r := one_pos.trans_le hr
  have hm : ∀ τ : ℝ, AEStronglyMeasurable (fun y => f (u y + τ • k y)) μ := fun τ =>
    hf.continuous.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable u).add ((Lp.aestronglyMeasurable k).const_smul τ))
  have hm' : AEStronglyMeasurable (fun y => f' (u y + (0 : ℝ) • k y) (k y)) μ :=
    hf.aestronglyMeasurable_deriv ((Lp.aestronglyMeasurable u).add
      ((Lp.aestronglyMeasurable k).const_smul (0 : ℝ))) (Lp.aestronglyMeasurable k)
  have hi : Integrable (fun y => f (u y + (0 : ℝ) • k y)) μ := by
    refine (hf.integrable_comp hr u).congr (ae_of_all μ fun y => ?_)
    change f (u y) = f (u y + (0 : ℝ) • k y)
    rw [zero_smul, add_zero]
  have hb : ∀ᵐ y ∂μ, ∀ τ ∈ Metric.ball (0 : ℝ) 1,
      ‖f' (u y + τ • k y) (k y)‖ ≤ C * (‖u y‖ + ‖k y‖) ^ r := ae_of_all μ fun y τ hτ => by
    refine hf.norm_deriv_le hr ((norm_add_le _ _).trans (add_le_add le_rfl ?_))
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (mem_ball_zero_iff.1 hτ).le
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := (0 : ℝ))
    (F := fun τ y => f (u y + τ • k y)) (F' := fun τ y => f' (u y + τ • k y) (k y))
    (Metric.ball_mem_nhds 0 one_pos) (Eventually.of_forall hm) hi hm' hb
    ((integrable_add_rpow h0 u k).const_mul C)
    (ae_of_all μ fun y τ _ => hf.hasDerivAt_add_smul (u y) (k y) τ)).2
  simp only [zero_smul, add_zero] at h
  exact h

/-- **The derivative of the integral along a curve in `L ^ r`.** -/
theorem hasDerivAt_integral [Fact (1 ≤ ENNReal.ofReal r)] (hr : 1 ≤ r)
    {β : ℝ → Lp E (ENNReal.ofReal r) μ} {k : Lp E (ENNReal.ofReal r) μ} {t : ℝ}
    (hβ : HasDerivAt β k t) :
    HasDerivAt (fun τ => ∫ y, f (β τ y) ∂μ) (∫ y, f' (β t y) (k y) ∂μ) t := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Lp E (ENNReal.ofReal r) μ → ℝ, ∀ u, Φ u = ∫ y, f (u y) ∂μ :=
    ⟨_, fun _ => rfl⟩
  have h1 : (fun τ => ∫ y, f (β τ y) ∂μ) = fun τ => Φ (β τ) := funext fun τ => (hΦ (β τ)).symm
  have h2 : HasDerivAt (fun τ : ℝ => Φ (β t + (τ - t) • k)) (∫ y, f' (β t y) (k y) ∂μ) t := by
    have h3 : ∀ τ : ℝ, Φ (β t + τ • k) = ∫ y, f (β t y + τ • k y) ∂μ := fun τ => by
      rw [hΦ]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add (β t) (τ • k), Lp.coeFn_smul τ k] with y h4 h5
      rw [h4, Pi.add_apply, h5, Pi.smul_apply]
    have h6 : HasDerivAt (fun τ : ℝ => Φ (β t + τ • k)) (∫ y, f' (β t y) (k y) ∂μ) (t - t) := by
      simp only [sub_self, h3]
      exact hf.hasDerivAt_line hr (β t) k
    exact h6.comp_sub_const t t
  have hc : Continuous fun τ : ℝ => β t + (τ - t) • k :=
    continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
  have hR1 : ∀ᶠ τ in 𝓝 t, ‖β τ‖ < ‖β t‖ + 1 :=
    hβ.continuousAt.norm.tendsto.eventually_lt_const (lt_add_one _)
  have hR2 : ∀ᶠ τ in 𝓝 t, ‖β t + (τ - t) • k‖ < ‖β t‖ + 1 :=
    hc.norm.continuousAt.tendsto.eventually_lt_const (by
      rw [sub_self, zero_smul, add_zero]
      exact lt_add_one _)
  have h7 := hasDerivAt_iff_isLittleO.1 h2
  have h8 := hasDerivAt_iff_isLittleO.1 hβ
  have h9 : (fun τ => Φ (β τ) - Φ (β t + (τ - t) • k)) =o[𝓝 t] fun τ => τ - t := by
    refine IsBigO.trans_isLittleO (IsBigO.of_bound
      (C * (2 ^ r * ((‖β t‖ + 1) ^ r + (‖β t‖ + 1) ^ r) + 1)) ?_) h8
    filter_upwards [hR1, hR2] with τ h10 h11
    rw [hΦ, hΦ, sub_sub]
    exact hf.abs_integral_sub_le hr _ _ h10.le h11.le
  rw [h1, hasDerivAt_iff_isLittleO]
  refine (h9.add h7).congr_left fun τ => ?_
  simp only [sub_self, zero_smul, add_zero]
  abel

end IsGrowth

end HyperbolicLatticeCouplings.Lib.Taut.Lr
