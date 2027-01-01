/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Area.Statement
public import QuaternionicCayleyMERigidity.Taut.Deform.Statement
public import QuaternionicCayleyMERigidity.Taut.Quotient.SingleMap
public import QuaternionicCayleyMERigidity.Taut.Stokes.Algebra
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# A Riemannian space in one chart: area formula, test functions and Stokes' theorem

`E` is a real inner product space of finite dimension with a Haar measure `μ`, and `L y` is, for each
`y`, an orthonormal frame of a Riemannian metric on `E`: the length of the tangent vector `v` at `y` is
`‖L y v‖`. The volume is `det (L y) dμ`, and `frameDeriv L Q y` is the derivative of `Q` at `y` in the frames
at `y` and at `Q y`; its determinant is the Jacobian of `Q`.

The area formula and Stokes' formula on `E`, which know nothing of `L`, are carried over to this space:
`areaFormula_frames`, `exists_testSystem` and `stokes_frames`. The last one says that the integral of
`d (Q^* ξ)` over the whole space is zero if `Q^* ξ` and `d (Q^* ξ)` are integrable and the space has a
proper function with bounded gradient. This is M. Gaffney's argument for complete Riemannian
manifolds (Ann. of Math. 60 (1954), 140-145).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Function Filter
open scoped ENNReal Topology

namespace QuaternionicCayleyMERigidity.Lib.Taut.Quotient

open Deform (frameDeriv)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : E → E ≃L[ℝ] E}

theorem det_comp_clm (A B : E →L[ℝ] E) : (A.comp B).det = A.det * B.det :=
  LinearMap.det_comp _ _

theorem det_frameDeriv (L : E → E ≃L[ℝ] E) (Q : E → E) (y : E) : (frameDeriv L Q y).det =
    (L (Q y) : E →L[ℝ] E).det * (fderiv ℝ Q y).det * ((L y : E →L[ℝ] E).det)⁻¹ := by
  rw [frameDeriv, det_comp_clm, det_comp_clm, ContinuousLinearEquiv.det_coe_symm]

theorem continuous_det_frame (hL : Continuous fun y => (L y : E →L[ℝ] E)) :
    Continuous fun y => (L y : E →L[ℝ] E).det :=
  ContinuousLinearMap.continuous_det.comp hL

theorem det_mul_det_frameDeriv (hp : ∀ y, 0 < (L y : E →L[ℝ] E).det) (Q : E → E) (y : E) :
    (L y : E →L[ℝ] E).det * (frameDeriv L Q y).det =
      (fderiv ℝ Q y).det * (L (Q y) : E →L[ℝ] E).det := by
  rw [det_frameDeriv L, mul_comm, mul_assoc, inv_mul_cancel₀ (hp y).ne', mul_one, mul_comm]

variable [MeasurableSpace E]

/-- The volume of the metric with the frames `L y`. -/
noncomputable def frameVol (μ : Measure E) (L : E → E ≃L[ℝ] E) : Measure E :=
  μ.withDensity fun y => ENNReal.ofReal (L y : E →L[ℝ] E).det

variable [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

section Volume

theorem integrableOn_frameVol_iff (hL : Continuous fun y => (L y : E →L[ℝ] E))
    (hp : ∀ y, 0 < (L y : E →L[ℝ] E).det) {f : E → ℝ} (S : Set E) :
    IntegrableOn f S (frameVol μ L) ↔
      IntegrableOn (fun y => (L y : E →L[ℝ] E).det * f y) S μ := by
  unfold IntegrableOn
  rw [frameVol, restrict_withDensity',
    integrable_withDensity_iff_integrable_smul₀'
      (continuous_det_frame hL).measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr (ae_of_all _ fun y => ?_)
  change (ENNReal.ofReal _).toReal * f y = _
  rw [ENNReal.toReal_ofReal (hp y).le]

theorem integrable_frameVol_iff (hL : Continuous fun y => (L y : E →L[ℝ] E))
    (hp : ∀ y, 0 < (L y : E →L[ℝ] E).det) {f : E → ℝ} :
    Integrable f (frameVol μ L) ↔ Integrable (fun y => (L y : E →L[ℝ] E).det * f y) μ := by
  rw [← integrableOn_univ, integrableOn_frameVol_iff hL hp, integrableOn_univ]

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem integral_frameVol (hL : Continuous fun y => (L y : E →L[ℝ] E))
    (hp : ∀ y, 0 < (L y : E →L[ℝ] E).det) (f : E → ℝ) :
    ∫ y, f y ∂frameVol μ L = ∫ y, (L y : E →L[ℝ] E).det * f y ∂μ := by
  rw [frameVol, integral_withDensity_eq_integral_toReal_smul₀
    (continuous_det_frame hL).measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change (ENNReal.ofReal _).toReal * f y = _
  rw [ENNReal.toReal_ofReal (hp y).le]

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem frameVol_absolutelyContinuous : frameVol μ L ≪ μ := withDensity_absolutelyContinuous _ _

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem absolutelyContinuous_frameVol (hL : Continuous fun y => (L y : E →L[ℝ] E))
    (hp : ∀ y, 0 < (L y : E →L[ℝ] E).det) : μ ≪ frameVol μ L :=
  withDensity_absolutelyContinuous'
    (continuous_det_frame hL).measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun y => (ENNReal.ofReal_pos.2 (hp y)).ne')

theorem frameVol_ne_top_of_isCompact (hL : Continuous fun y => (L y : E →L[ℝ] E))
    (hp : ∀ y, 0 < (L y : E →L[ℝ] E).det) {S : Set E} (hS : IsCompact S) :
    frameVol μ L S ≠ ∞ := by
  have h1 : IntegrableOn (fun _ : E => (1 : ℝ)) S (frameVol μ L) := by
    rw [integrableOn_frameVol_iff hL hp]
    exact ((continuous_det_frame hL).mul continuous_const).continuousOn.integrableOn_compact hS
  have h2 := (integrableOn_const_iff (C := (1 : ℝ)) enorm_ne_top).1 h1
  exact (h2.resolve_left (by simp)).ne

end Volume

section Area

theorem measurable_det_frameDeriv (hL : Continuous fun y => (L y : E →L[ℝ] E)) {Q : E → E}
    (hQ : Continuous Q) : Measurable fun y => (frameDeriv L Q y).det := by
  have h1 : Measurable fun y => (fderiv ℝ Q y).det :=
    ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ Q)
  have h2 := (((continuous_det_frame hL).comp hQ).measurable.mul h1).mul
    (continuous_det_frame hL).measurable.inv
  have h3 : (fun y => (frameDeriv L Q y).det) = fun y =>
      (L (Q y) : E →L[ℝ] E).det * (fderiv ℝ Q y).det * ((L y : E →L[ℝ] E).det)⁻¹ :=
    funext fun y => det_frameDeriv L Q y
  rw [h3]
  exact h2

/-- **The area formula in the frames.** -/
theorem areaFormula_frames (hL : Continuous fun y => (L y : E →L[ℝ] E))
    (hp : ∀ y, 0 < (L y : E →L[ℝ] E).det) (h1 : Area.AreaFormula μ)
    (h2 : Area.SignedAreaFormula μ ℝ) {Q : E → E} (hQ : LocallyLipschitz Q) :
    AreaFormula (frameVol μ L) (frameVol μ L) Q (fun y => (frameDeriv L Q y).det)
      (Area.signedCount Q univ) where
  null := by
    intro S hS h0
    have h3 : μ S = 0 := absolutelyContinuous_frameVol hL hp h0
    have hd : Measurable fun y => ENNReal.ofReal |(fderiv ℝ Q y).det| :=
      (continuous_abs.measurable.comp (ContinuousLinearMap.continuous_det.measurable.comp
        (measurable_fderiv ℝ Q))).ennreal_ofReal
    have hi : Measurable (S.indicator fun _ => (1 : ℝ≥0∞)) := measurable_const.indicator hS
    have h4 := h1 isOpen_univ hQ.locallyLipschitzOn
      (f := S.indicator fun _ => (1 : ℝ≥0∞)) hi.aemeasurable
    have h5 : ∫⁻ z, (Area.count Q univ z : ℝ≥0∞) * S.indicator (fun _ => (1 : ℝ≥0∞)) z ∂μ = 0 := by
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with z hz
      rw [indicator_of_notMem hz, mul_zero]
    rw [h5, Measure.restrict_univ] at h4
    have h6 : ∀ᵐ y ∂μ, ENNReal.ofReal |(fderiv ℝ Q y).det| *
        S.indicator (fun _ => (1 : ℝ≥0∞)) (Q y) = 0 :=
      (lintegral_eq_zero_iff (hd.mul (hi.comp hQ.continuous.measurable))).1 h4
    have h7 : ∀ᵐ y ∂frameVol μ L, ENNReal.ofReal |(fderiv ℝ Q y).det| *
        S.indicator (fun _ => (1 : ℝ≥0∞)) (Q y) = 0 :=
      (frameVol_absolutelyContinuous (μ := μ) (L := L)).ae_le h6
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_restrict_mem (hQ.continuous.measurable hS),
      ae_restrict_of_ae h7] with y hy h9
    rw [indicator_of_mem (show Q y ∈ S from hy), mul_one, ENNReal.ofReal_eq_zero] at h9
    have h8 : (fderiv ℝ Q y).det = 0 := abs_eq_zero.1 (le_antisymm h9 (abs_nonneg _))
    rw [det_frameDeriv L, h8, mul_zero, zero_mul, enorm_zero]
  signed := by
    intro g hg hint
    have h3 : ∀ y, (L y : E →L[ℝ] E).det * ((frameDeriv L Q y).det * g (Q y)) =
        (fderiv ℝ Q y).det • ((L (Q y) : E →L[ℝ] E).det * g (Q y)) := by
      intro y
      rw [← mul_assoc, det_mul_det_frameDeriv hp, smul_eq_mul, mul_assoc]
    have h4 : Measurable fun z => (L z : E →L[ℝ] E).det * g z :=
      (continuous_det_frame hL).measurable.mul hg
    rw [integrable_frameVol_iff hL hp] at hint
    have h5 : IntegrableOn (fun y => (fderiv ℝ Q y).det •
        ((L (Q y) : E →L[ℝ] E).det * g (Q y))) univ μ := by
      rw [integrableOn_univ]
      exact hint.congr (ae_of_all _ h3)
    obtain ⟨h6, h7⟩ := h2 isOpen_univ hQ.locallyLipschitzOn
      (f := fun z => (L z : E →L[ℝ] E).det * g z) h4.aestronglyMeasurable h5
    have h8 : ∀ z, (Area.signedCount Q univ z : ℝ) • ((L z : E →L[ℝ] E).det * g z) =
        (L z : E →L[ℝ] E).det * ((Area.signedCount Q univ z : ℝ) * g z) := by
      intro z
      rw [smul_eq_mul]
      ring
    constructor
    · rw [integrable_frameVol_iff hL hp]
      exact h6.congr (ae_of_all _ h8)
    · rw [integral_frameVol hL hp, integral_frameVol hL hp]
      calc ∫ y, (L y : E →L[ℝ] E).det * ((frameDeriv L Q y).det * g (Q y)) ∂μ
          = ∫ y in univ, (fderiv ℝ Q y).det • ((L (Q y) : E →L[ℝ] E).det * g (Q y)) ∂μ := by
            rw [Measure.restrict_univ]
            exact integral_congr_ae (ae_of_all _ h3)
        _ = ∫ z, (Area.signedCount Q univ z : ℝ) • ((L z : E →L[ℝ] E).det * g z) ∂μ := h7
        _ = ∫ z, (L z : E →L[ℝ] E).det * ((Area.signedCount Q univ z : ℝ) * g z) ∂μ :=
            integral_congr_ae (ae_of_all _ h8)

end Area

end QuaternionicCayleyMERigidity.Lib.Taut.Quotient
