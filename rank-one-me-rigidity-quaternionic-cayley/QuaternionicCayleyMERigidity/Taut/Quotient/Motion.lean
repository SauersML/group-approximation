/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Frame.Chart
public import QuaternionicCayleyMERigidity.Taut.Lattice.Orientation
public import QuaternionicCayleyMERigidity.Taut.Model.Volume
public import QuaternionicCayleyMERigidity.Taut.Quotient.Frames
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The motions of hyperbolic space in the chart

The frame at `y` is the derivative at `y` of the map `z ↦ (boost (chart y))⁻¹ • chart z`, and the norm
of this map at `z` is `tanh d(y, z)`. So everything about the metric at a point follows from the
distance: a motion keeps the length of tangent vectors (`norm_frame_fderiv_smul`), hence the volume
(`measurePreserving_motion`), and a function that changes by at most a constant times the distance has
a bounded gradient. The function used later is `log (1 + |y|²) = 2 log cosh d(0, y)`
(`exists_potential`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Module
open scoped Topology ContDiff ENNReal RealInnerProductSpace

namespace QuaternionicCayleyMERigidity.Lib.Taut.Quotient

open Deform (frameDeriv)

/-- A bound between two maps that vanish at `y` passes to their derivatives at `y`. -/
theorem norm_fderiv_le_of_norm_le {E F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {f : E → F} {g : E → F'} {f' : E →L[ℝ] F} {g' : E →L[ℝ] F'} {y : E} (hf : HasFDerivAt f f' y)
    (hg : HasFDerivAt g g' y) (hf0 : f y = 0) (hg0 : g y = 0) {C : ℝ}
    (h : ∀ᶠ z in 𝓝 y, ‖g z‖ ≤ C * ‖f z‖) (v : E) : ‖g' v‖ ≤ C * ‖f' v‖ := by
  have hc : Tendsto (fun n : ℕ => ‖(n : ℝ)‖) atTop atTop :=
    tendsto_norm_atTop_atTop.comp tendsto_natCast_atTop_atTop
  have t1 := (hf.lim v hc).norm.const_mul C
  have t2 := (hg.lim v hc).norm
  have t3 : Tendsto (fun n : ℕ => y + (n : ℝ)⁻¹ • v) atTop (𝓝 y) := by
    have h1 := ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const v).const_add y
    rwa [zero_smul, add_zero] at h1
  refine le_of_tendsto_of_tendsto t2 t1 ?_
  filter_upwards [t3.eventually h] with n hn
  rw [hf0, hg0, sub_zero, sub_zero, norm_smul, norm_smul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hn (norm_nonneg _)

/-- The determinant of a linear isometry is `1` or `-1`. -/
theorem abs_det_eq_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {A : E →L[ℝ] E}
    (h : ∀ v, ‖A v‖ = ‖v‖) : |A.det| = 1 := by
  let e : E ≃ₗᵢ[ℝ] E := LinearIsometry.toLinearIsometryEquiv ⟨(A : E →ₗ[ℝ] E), h⟩ rfl
  have h1 : (A : E →ₗ[ℝ] E) '' Metric.ball 0 1 = Metric.ball 0 1 := by
    have h2 := e.image_ball 0 1
    rwa [map_zero] at h2
  have h3 := Measure.addHaar_image_linearMap (volume : Measure E) (A : E →ₗ[ℝ] E) (Metric.ball 0 1)
  rw [h1] at h3
  have h4 : ENNReal.ofReal |A.det| * volume (Metric.ball (0 : E) 1) =
      1 * volume (Metric.ball (0 : E) 1) := by
    rw [one_mul]
    exact h3.symm
  have h5 := (ENNReal.mul_left_inj (Metric.measure_ball_pos volume (0 : E) one_pos).ne'
    measure_ball_lt_top.ne).1 h4
  exact ENNReal.ofReal_eq_one.1 h5

section Chart

open scoped ChartAction

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  {n : ℕ}

/-- A motion after the chart is smooth. -/
theorem contDiff_val_smul_chart (g : hypGroup K n) :
    ContDiff ℝ 1 fun z : V K n => ((g • chart z : Hyp K n) : V K n) :=
  ((contDiffOn_frac_ball g).of_le (by simp)).comp_contDiff contDiff_val_chart
    fun z => mem_ball_zero_iff.2 (chart z : Hyp K n).norm_lt

omit [StarRing K] [IsHypScalar K] in
theorem chart_symm_eq (p : Hyp K n) :
    chart.symm p = (OpenPartialHomeomorph.univUnitBall (E := V K n)).symm (p : V K n) := by
  obtain ⟨v, rfl⟩ := (chart (K := K) (n := n)).surjective p
  rw [Homeomorph.symm_apply_apply]
  exact ((OpenPartialHomeomorph.univUnitBall (E := V K n)).left_inv (mem_univ v)).symm

/-- A motion is smooth in the chart. -/
theorem contDiff_smul (g : hypGroup K n) : ContDiff ℝ 1 fun y : V K n => g • y := by
  have h : (fun y : V K n => g • y) = fun y =>
      (OpenPartialHomeomorph.univUnitBall (E := V K n)).symm ((g • chart y : Hyp K n) : V K n) :=
    funext fun y => chart_symm_eq (g • chart y)
  rw [h]
  exact OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.comp_contDiff (contDiff_val_smul_chart g)
    fun y => mem_ball_zero_iff.2 (g • chart y : Hyp K n).norm_lt

theorem hasFDerivAt_smul (g : hypGroup K n) (y : V K n) :
    HasFDerivAt (fun y : V K n => g • y) (fderiv ℝ (fun y : V K n => g • y) y) y :=
  ((contDiff_smul g).differentiable one_ne_zero y).hasFDerivAt

theorem hasFDerivAt_frame (y : V K n) :
    HasFDerivAt (fun z : V K n => (((boost (chart y))⁻¹ • chart z : Hyp K n) : V K n)) (frame y) y :=
  ((contDiff_val_smul_chart _).differentiable one_ne_zero y).hasFDerivAt

theorem norm_boost_inv_smul (x z : Hyp K n) :
    ‖(((boost x)⁻¹ • z : Hyp K n) : V K n)‖ = Real.tanh (dist x z) := by
  have h := dist_smul (boost x)⁻¹ x z
  rw [boost_inv_smul] at h
  rw [← h, Hyp.tanh_dist_zero]

theorem boost_inv_smul_chart_self (y : V K n) :
    (((boost (chart y))⁻¹ • chart y : Hyp K n) : V K n) = 0 := by
  rw [boost_inv_smul, Hyp.val_zero]

/-- **A motion keeps the length of tangent vectors.** -/
theorem norm_frame_fderiv_smul (g : hypGroup K n) (y v : V K n) :
    ‖frame (g • y) (fderiv ℝ (fun y : V K n => g • y) y v)‖ = ‖frame y v‖ := by
  have h1 := hasFDerivAt_frame y
  have h2 := (hasFDerivAt_frame (g • y)).comp y (hasFDerivAt_smul g y)
  have h3 : ∀ z : V K n, ‖(((boost (chart (g • y)))⁻¹ • chart (g • z) : Hyp K n) : V K n)‖ =
      ‖(((boost (chart y))⁻¹ • chart z : Hyp K n) : V K n)‖ := by
    intro z
    rw [norm_boost_inv_smul, norm_boost_inv_smul, chart_smul, chart_smul, dist_smul]
  have h4 := boost_inv_smul_chart_self (g • y)
  refine le_antisymm ?_ ?_
  · have h5 := norm_fderiv_le_of_norm_le h1 h2 (boost_inv_smul_chart_self y) h4 (C := 1)
      (Eventually.of_forall fun z => by
        rw [one_mul]
        exact (h3 z).le) v
    rwa [one_mul] at h5
  · have h5 := norm_fderiv_le_of_norm_le h2 h1 h4 (boost_inv_smul_chart_self y) (C := 1)
      (Eventually.of_forall fun z => by
        rw [one_mul]
        exact (h3 z).ge) v
    rwa [one_mul] at h5

/-! ### The orientation -/

/-- The chart preserves the orientation of `K ^ n`. -/
theorem det_fderiv_chart_pos (y : V K n) :
    0 < (fderiv ℝ (fun z : V K n => ((chart z : Hyp K n) : V K n)) y).det := by
  have hs0 : 0 < 1 + ‖y‖ ^ 2 := by positivity
  set s := √(1 + ‖y‖ ^ 2) with hs
  have hsp : 0 < s := Real.sqrt_pos.2 hs0
  have hsq : s ^ 2 = 1 + ‖y‖ ^ 2 := Real.sq_sqrt hs0.le
  have h1 : HasDerivAt (fun t : ℝ => (√(1 + t))⁻¹) (-(1 / (2 * s)) / s ^ 2) (‖y‖ ^ 2) := by
    have h2 : HasDerivAt (fun t : ℝ => 1 + t) 1 (‖y‖ ^ 2) := (hasDerivAt_id _).const_add 1
    exact (h2.sqrt hs0.ne').inv hsp.ne'
  have h3 := h1.comp_hasFDerivAt y (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have h4 := h3.smul (hasFDerivAt_id y)
  have h5 : fderiv ℝ (fun z : V K n => ((chart z : Hyp K n) : V K n)) y = _ := h4.fderiv
  rw [h5]
  set A : V K n →L[ℝ] V K n := s⁻¹ • ContinuousLinearMap.id ℝ (V K n) with hA
  have h6 : 0 < A.det := by
    have h7 : A.det = s⁻¹ ^ finrank ℝ (V K n) := by
      have h8 := LinearMap.det_smul (s⁻¹) (LinearMap.id : V K n →ₗ[ℝ] V K n)
      rw [LinearMap.det_id, mul_one] at h8
      exact h8
    rw [h7]
    positivity
  have h9 : Stokes.adj A y = (s * A.det) • y := by
    have h10 : s⁻¹ • Stokes.adj A y = A.det • y := Stokes.apply_adj_apply A y
    rw [mul_smul, ← h10, smul_smul, mul_inv_cancel₀ hsp.ne', one_smul]
  change 0 < (A + ((-(1 / (2 * s)) / s ^ 2) • (2 • innerSL ℝ y)).smulRight y).det
  rw [Stokes.det_add_smulRight, h9, map_smul]
  have h11 : ((-(1 / (2 * s)) / s ^ 2) • (2 • innerSL ℝ y)) y =
      (-(1 / (2 * s)) / s ^ 2) * (2 * ‖y‖ ^ 2) := by
    change (-(1 / (2 * s)) / s ^ 2) * (2 • ⟪y, y⟫) = _
    rw [real_inner_self_eq_norm_sq, nsmul_eq_mul]
    rfl
  rw [h11, smul_eq_mul]
  have h12 : A.det + s * A.det * ((-(1 / (2 * s)) / s ^ 2) * (2 * ‖y‖ ^ 2)) = A.det * (s ^ 2)⁻¹ := by
    have h13 : ‖y‖ ^ 2 = s ^ 2 - 1 := by rw [hsq, add_sub_cancel_left]
    rw [h13]
    field_simp
    ring
  rw [h12]
  positivity

/-- An element that preserves the orientation in the ball preserves it in the chart. -/
theorem det_fderiv_smul_pos {Γ : Subgroup (hypGroup K n)}
    (hΓ : OrientedInChart Γ (Hyp.val : Hyp K n → V K n)) (g : Γ) (y : V K n) :
    0 < (fderiv ℝ (fun y : V K n => (g : hypGroup K n) • y) y).det := by
  obtain ⟨a, ha, hag, hdet⟩ := hΓ g
  rw [range_hypVal] at ha
  have hκ : ∀ y : V K n, HasFDerivAt (fun z : V K n => ((chart z : Hyp K n) : V K n))
      (fderiv ℝ (fun z : V K n => ((chart z : Hyp K n) : V K n)) y) y := fun y =>
    ((contDiff_val_chart (k := 1)).differentiable one_ne_zero y).hasFDerivAt
  have h1 : HasFDerivAt a (fderiv ℝ a ((chart y : Hyp K n) : V K n)) ((chart y : Hyp K n) : V K n) :=
    ((ha.contDiffAt (Metric.isOpen_ball.mem_nhds
      (mem_ball_zero_iff.2 (chart y : Hyp K n).norm_lt))).differentiableAt (by simp)).hasFDerivAt
  have h2 := h1.comp y (hκ y)
  have h3 := (hκ ((g : hypGroup K n) • y)).comp y (hasFDerivAt_smul (g : hypGroup K n) y)
  have h4 : (fun z : V K n => ((chart ((g : hypGroup K n) • z) : Hyp K n) : V K n)) =
      fun z => a ((chart z : Hyp K n) : V K n) := by
    funext z
    rw [chart_smul]
    exact (hag (chart z)).symm
  have h5 : HasFDerivAt (fun z : V K n => a ((chart z : Hyp K n) : V K n))
      ((fderiv ℝ (fun z : V K n => ((chart z : Hyp K n) : V K n)) ((g : hypGroup K n) • y)).comp
        (fderiv ℝ (fun y : V K n => (g : hypGroup K n) • y) y)) y := by
    rw [← h4]
    exact h3
  have h6 := congrArg ContinuousLinearMap.det (h2.unique h5)
  rw [det_comp_clm, det_comp_clm] at h6
  have h8 : 0 < (fderiv ℝ a ((chart y : Hyp K n) : V K n)).det := hdet (chart y)
  have h9 := mul_pos h8 (det_fderiv_chart_pos y)
  rw [h6] at h9
  exact (mul_pos_iff_of_pos_left (det_fderiv_chart_pos _)).1 h9

/-! ### The volume -/

section Frames

variable {L : V K n → V K n ≃L[ℝ] V K n} (hL : ∀ y, (L y : V K n →L[ℝ] V K n) = frame y)

include hL

/-- **The derivative of a motion in the frames is an isometry.** -/
theorem norm_frameDeriv_smul (g : hypGroup K n) (y v : V K n) :
    ‖frameDeriv L (fun y => g • y) y v‖ = ‖v‖ := by
  have h1 : ∀ y v, L y v = frame y v := fun y v => congrArg (fun A : V K n →L[ℝ] V K n => A v) (hL y)
  change ‖L (g • y) (fderiv ℝ (fun y : V K n => g • y) y ((L y).symm v))‖ = ‖v‖
  rw [h1, norm_frame_fderiv_smul, ← h1, ContinuousLinearEquiv.apply_symm_apply]

variable [MeasurableSpace K] [BorelSpace K]

theorem abs_det_frameDeriv_smul (g : hypGroup K n) (y : V K n) :
    |(frameDeriv L (fun y => g • y) y).det| = 1 :=
  abs_det_eq_one (norm_frameDeriv_smul hL g y)

/-- **A motion that preserves the orientation has Jacobian `1`.** -/
theorem det_frameDeriv_smul (hp : ∀ y, 0 < (L y : V K n →L[ℝ] V K n).det)
    {Γ : Subgroup (hypGroup K n)} (hΓ : OrientedInChart Γ (Hyp.val : Hyp K n → V K n)) (g : Γ)
    (y : V K n) : (frameDeriv L (fun y => (g : hypGroup K n) • y) y).det = 1 := by
  have h1 : 0 < (frameDeriv L (fun y => (g : hypGroup K n) • y) y).det := by
    rw [det_frameDeriv L]
    exact mul_pos (mul_pos (hp _) (det_fderiv_smul_pos hΓ g y)) (inv_pos.2 (hp y))
  rw [← abs_of_pos h1]
  exact abs_det_frameDeriv_smul hL g y

/-- **A motion preserves the volume.** -/
theorem measurePreserving_motion (hp : ∀ y, 0 < (L y : V K n →L[ℝ] V K n).det)
    (μ : Measure (V K n)) [μ.IsAddHaarMeasure] (g : hypGroup K n) :
    MeasurePreserving (fun y : V K n => g • y)
      (μ.withDensity fun y => ENNReal.ofReal (L y : V K n →L[ℝ] V K n).det)
      (μ.withDensity fun y => ENNReal.ofReal (L y : V K n →L[ℝ] V K n).det) := by
  have hm : Measurable fun y : V K n => g • y := (contDiff_smul g).continuous.measurable
  refine ⟨hm, Measure.ext fun S hS => ?_⟩
  have h1 : (fun y : V K n => g • y) '' ((fun y : V K n => g • y) ⁻¹' S) = S :=
    image_preimage_eq S (MulAction.surjective g)
  have h2 := lintegral_image_eq_lintegral_abs_det_fderiv_mul μ (hm hS)
    (fun y _ => (hasFDerivAt_smul g y).hasFDerivWithinAt) (MulAction.injective g).injOn
    fun y => ENNReal.ofReal (L y : V K n →L[ℝ] V K n).det
  rw [h1] at h2
  rw [Measure.map_apply hm hS, withDensity_apply _ (hm hS), withDensity_apply _ hS, h2]
  refine lintegral_congr fun y => ?_
  have h3 := abs_det_frameDeriv_smul hL g y
  have h4 : (frameDeriv L (fun y => g • y) y).det = (L (g • y) : V K n →L[ℝ] V K n).det *
      (fderiv ℝ (fun y : V K n => g • y) y).det * ((L y : V K n →L[ℝ] V K n).det)⁻¹ :=
    det_frameDeriv L _ y
  rw [h4, abs_mul, abs_mul, abs_of_pos (hp (g • y)), abs_of_pos (inv_pos.2 (hp y)),
    mul_inv_eq_one₀ (hp y).ne'] at h3
  change ENNReal.ofReal (L y : V K n →L[ℝ] V K n).det =
    ENNReal.ofReal |(fderiv ℝ (fun y : V K n => g • y) y).det| *
      ENNReal.ofReal (L (g • y) : V K n →L[ℝ] V K n).det
  rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_comm, h3]

end Frames

/-! ### A proper function with bounded gradient -/

theorem cosh_dist_zero_chart (z : V K n) :
    Real.cosh (dist (0 : Hyp K n) (chart z)) = √(1 + ‖z‖ ^ 2) := by
  have hs0 : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have h1 : 1 - ‖((chart z : Hyp K n) : V K n)‖ ^ 2 = (1 + ‖z‖ ^ 2)⁻¹ := by
    rw [val_chart, norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hs0.le]
    field_simp
    ring
  rw [Hyp.cosh_dist_zero, ch, h1, Real.sqrt_inv, inv_inv]

theorem log_sub_le (y z : V K n) : Real.log (1 + ‖z‖ ^ 2) - Real.log (1 + ‖y‖ ^ 2) ≤
    2 * dist (chart y : Hyp K n) (chart z) := by
  set d := dist (chart y : Hyp K n) (chart z) with hd
  set r := dist (0 : Hyp K n) (chart y) with hr
  have hy : 0 < 1 + ‖y‖ ^ 2 := by positivity
  have hz : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have h1 : √(1 + ‖z‖ ^ 2) ≤ √(1 + ‖y‖ ^ 2) * Real.exp d := by
    rw [← cosh_dist_zero_chart, ← cosh_dist_zero_chart]
    have h2 : Real.cosh (dist (0 : Hyp K n) (chart z)) ≤ Real.cosh (r + d) := by
      refine Real.cosh_le_cosh.2 ?_
      rw [abs_of_nonneg dist_nonneg, abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
      exact dist_triangle _ _ _
    have h3 : 0 ≤ Real.sinh d := Real.sinh_nonneg_iff.2 dist_nonneg
    have h4 : Real.sinh r * Real.sinh d ≤ Real.cosh r * Real.sinh d :=
      mul_le_mul_of_nonneg_right (Real.sinh_lt_cosh r).le h3
    rw [Real.cosh_add] at h2
    rw [← Real.cosh_add_sinh, mul_add]
    linarith
  have h5 : 1 + ‖z‖ ^ 2 ≤ (1 + ‖y‖ ^ 2) * Real.exp (2 * d) := by
    have h6 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [mul_pow, Real.sq_sqrt hz.le, Real.sq_sqrt hy.le, ← Real.exp_nat_mul, Nat.cast_ofNat] at h6
  have h7 := Real.log_le_log hz h5
  rw [Real.log_mul hy.ne' (Real.exp_ne_zero _), Real.log_exp] at h7
  linarith

/-- A smooth function with compact sublevel sets and bounded gradient. -/
theorem exists_potential : ∃ (ρ : V K n → ℝ) (C : ℝ), ContDiff ℝ 1 ρ ∧
    (∀ r, IsCompact {y | ρ y ≤ r}) ∧ ∀ y v, |fderiv ℝ ρ y v| ≤ C * ‖frame y v‖ := by
  have hpos : ∀ y : V K n, 0 < 1 + ‖y‖ ^ 2 := fun y => by positivity
  have hρ : ContDiff ℝ 1 fun y : V K n => Real.log (1 + ‖y‖ ^ 2) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).log fun y => (hpos y).ne'
  refine ⟨fun y => Real.log (1 + ‖y‖ ^ 2), 2 * Real.cosh 1, hρ, fun r => ?_, fun y v => ?_⟩
  · refine (isCompact_closedBall (0 : V K n) (√(Real.exp r))).of_isClosed_subset
      (isClosed_le hρ.continuous continuous_const) fun y hy => ?_
    have h1 : 1 + ‖y‖ ^ 2 ≤ Real.exp r := (Real.log_le_iff_le_exp (hpos y)).1 hy
    rw [mem_closedBall_zero_iff]
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
  · have h1 : HasFDerivAt (fun z : V K n => Real.log (1 + ‖z‖ ^ 2) - Real.log (1 + ‖y‖ ^ 2))
        (fderiv ℝ (fun y : V K n => Real.log (1 + ‖y‖ ^ 2)) y) y :=
      ((hρ.differentiable one_ne_zero y).hasFDerivAt).sub_const _
    have h2 : ∀ᶠ z in 𝓝 y, dist (chart y : Hyp K n) (chart z) < 1 := by
      have h3 : Continuous fun z : V K n => dist (chart y : Hyp K n) (chart z) :=
        continuous_const.dist chart.continuous
      refine h3.continuousAt.eventually_lt continuousAt_const ?_
      rw [dist_self]
      exact one_pos
    have h4 := norm_fderiv_le_of_norm_le (hasFDerivAt_frame y) h1 (boost_inv_smul_chart_self y)
      (sub_self _) (C := 2 * Real.cosh 1) (h2.mono fun z hz => ?_) v
    · exact h4
    · rw [norm_boost_inv_smul, Real.norm_eq_abs]
      set d := dist (chart y : Hyp K n) (chart z) with hd
      have hd0 : 0 ≤ d := dist_nonneg
      have h5 : |Real.log (1 + ‖z‖ ^ 2) - Real.log (1 + ‖y‖ ^ 2)| ≤ 2 * d := by
        rw [abs_le]
        have h6 := log_sub_le y z
        have h7 := log_sub_le z y
        rw [dist_comm] at h7
        constructor <;> linarith
      have h8 : d ≤ Real.cosh 1 * Real.tanh d := by
        have h9 : d ≤ Real.sinh d := Real.self_le_sinh_iff.2 hd0
        have h10 : Real.cosh d ≤ Real.cosh 1 := by
          refine Real.cosh_le_cosh.2 ?_
          rw [abs_of_nonneg hd0, abs_one]
          exact hz.le
        have h11 : 0 ≤ Real.sinh d := hd0.trans h9
        rw [Real.tanh_eq_sinh_div_cosh, mul_div_assoc', le_div_iff₀ (Real.cosh_pos d)]
        calc d * Real.cosh d ≤ Real.sinh d * Real.cosh 1 :=
              mul_le_mul h9 h10 (Real.cosh_pos d).le h11
          _ = Real.cosh 1 * Real.sinh d := mul_comm _ _
      calc |Real.log (1 + ‖z‖ ^ 2) - Real.log (1 + ‖y‖ ^ 2)| ≤ 2 * d := h5
        _ ≤ 2 * (Real.cosh 1 * Real.tanh d) := by linarith
        _ = 2 * Real.cosh 1 * Real.tanh d := by ring

end Chart

end QuaternionicCayleyMERigidity.Lib.Taut.Quotient
