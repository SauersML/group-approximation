/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Quotient.Frames

/-!
# Stokes' theorem on the whole space

`exists_testSystem` makes the test functions of the degree theorem out of smooth vector fields with
compact support, and `stokes_frames` says that the pullbacks of the corresponding exact forms have
integral zero, as soon as they and their primitives are integrable. The cut-off functions come from a
proper function `ρ` whose gradient is bounded in the metric (M. Gaffney, Ann. of Math. 60 (1954),
140-145).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Function Filter
open scoped ENNReal Topology ContDiff

namespace QuaternionicCayleyMERigidity.Lib.Taut.Quotient

open Deform (frameDeriv)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : E → E ≃L[ℝ] E}

/-- The density of the exact form with primitive `ξ`, with respect to the volume of the metric. -/
noncomputable def exactDensity (L : E → E ≃L[ℝ] E) (ξ : E → E) (z : E) : ℝ :=
  ((L z : E →L[ℝ] E).det)⁻¹ * Stokes.divergence ξ z

theorem continuous_exactDensity (hL : Continuous fun y => (L y : E →L[ℝ] E))
    (hp : ∀ y, 0 < (L y : E →L[ℝ] E).det) {ξ : E → E} (hξ : ContDiff ℝ 1 ξ) :
    Continuous (exactDensity L ξ) :=
  ((continuous_det_frame hL).inv₀ fun y => (hp y).ne').mul
    (Stokes.continuous_trace.comp (hξ.continuous_fderiv one_ne_zero))

omit [FiniteDimensional ℝ E] in
theorem exactDensity_eq_zero {ξ : E → E} {z : E} (hz : z ∉ tsupport ξ) : exactDensity L ξ z = 0 := by
  rw [exactDensity, Stokes.divergence, fderiv_of_notMem_tsupport ℝ hz, ContinuousLinearMap.toLinearMap_zero,
    map_zero, mul_zero]

omit [FiniteDimensional ℝ E] in
theorem hasCompactSupport_exactDensity {ξ : E → E} (hξ : HasCompactSupport ξ) :
    HasCompactSupport (exactDensity L ξ) :=
  HasCompactSupport.intro hξ.isCompact fun _ hz => exactDensity_eq_zero hz

section Tests

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The test functions that belong to smooth fields with compact support. -/
theorem exists_testSystem (hL : Continuous fun y => (L y : E →L[ℝ] E))
    (hp : ∀ y, 0 < (L y : E →L[ℝ] E).det) (hC : Stokes.ConstancyTest μ) :
    ∃ T : TestSystem (frameVol μ L), (∀ j, T.K j = Metric.closedBall 0 (j : ℝ)) ∧
      ∀ φ ∈ T.tests, ∃ ξ : E → E, ContDiff ℝ 1 ξ ∧ HasCompactSupport ξ ∧ φ = exactDensity L ξ := by
  obtain ⟨S, -, hS, hconst⟩ := hC univ isOpen_univ isPreconnected_univ
  have hS1 : ∀ ξ ∈ S, ContDiff ℝ 1 ξ := fun ξ hξ => (hS ξ hξ).1.of_le (by simp)
  refine ⟨{
    K := fun j => Metric.closedBall 0 (j : ℝ)
    measurableSet_K := fun j => Metric.isClosed_closedBall.measurableSet
    measure_K_ne_top := fun j => frameVol_ne_top_of_isCompact hL hp (isCompact_closedBall _ _)
    iUnion_K := Metric.iUnion_closedBall_nat 0
    tests := {φ | ∃ ξ ∈ S, φ = exactDensity L ξ}
    measurable_of_mem := ?_
    bounded_of_mem := ?_
    support_of_mem := ?_
    const := ?_ }, fun _ => rfl, ?_⟩
  · rintro _ ⟨ξ, hξ, rfl⟩
    exact (continuous_exactDensity hL hp (hS1 ξ hξ)).measurable
  · rintro _ ⟨ξ, hξ, rfl⟩
    exact (hasCompactSupport_exactDensity (hS ξ hξ).2.1).exists_bound_of_continuous
      (continuous_exactDensity hL hp (hS1 ξ hξ))
  · rintro _ ⟨ξ, hξ, rfl⟩
    obtain ⟨r, hr⟩ := (hS ξ hξ).2.1.isCompact.isBounded.subset_closedBall 0
    obtain ⟨j, hj⟩ := exists_nat_ge r
    exact ⟨j, fun z hz => exactDensity_eq_zero fun h =>
      hz (Metric.closedBall_subset_closedBall hj (hr h))⟩
  · intro D hD h0
    have h1 : LocallyIntegrableOn D univ μ := by
      rw [locallyIntegrableOn_univ, locallyIntegrable_iff]
      intro A hA
      obtain ⟨r, hr⟩ := hA.isBounded.subset_closedBall 0
      obtain ⟨j, hj⟩ := exists_nat_ge r
      have h2 := (integrableOn_frameVol_iff hL hp _).1 (hD j)
      have h3 := h2.continuousOn_mul
        ((continuous_det_frame hL).inv₀ fun y => (hp y).ne').continuousOn (isCompact_closedBall _ _)
      have h6 : IntegrableOn D (Metric.closedBall 0 (j : ℝ)) μ :=
        h3.congr_fun_ae (ae_of_all _ fun y => inv_mul_cancel_left₀ (hp y).ne' (D y))
      exact h6.mono_set (hr.trans (Metric.closedBall_subset_closedBall hj))
    have h4 : ∀ ξ ∈ S, ∫ z, D z * Stokes.divergence ξ z ∂μ = 0 := by
      intro ξ hξ
      have h5 := h0 _ ⟨ξ, hξ, rfl⟩
      rw [integral_frameVol hL hp] at h5
      rw [← h5]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      change D z * Stokes.divergence ξ z =
        (L z : E →L[ℝ] E).det * (D z * (((L z : E →L[ℝ] E).det)⁻¹ * Stokes.divergence ξ z))
      rw [mul_left_comm, mul_inv_cancel_left₀ (hp z).ne']
    obtain ⟨c, hc⟩ := hconst D h1 h4
    rw [Measure.restrict_univ] at hc
    exact ⟨c, frameVol_absolutelyContinuous.ae_le hc⟩
  · rintro _ ⟨ξ, hξ, rfl⟩
    exact ⟨ξ, hS1 ξ hξ, (hS ξ hξ).2.1, rfl⟩

end Tests

section Cutoff

theorem exists_bound_deriv_smoothTransition : ∃ B : ℝ, ∀ t, ‖deriv Real.smoothTransition t‖ ≤ B := by
  have h1 : ContDiff ℝ 1 Real.smoothTransition := by
    exact_mod_cast Real.smoothTransition.contDiff (n := 1)
  have h2 : HasCompactSupport (deriv Real.smoothTransition) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun t ht => ?_
    rcases lt_or_ge t 0 with h | h
    · have h3 : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds h] with s hs
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
      rw [h3.deriv_eq, deriv_const]
    · have h4 : 1 < t := not_le.1 fun h' => ht ⟨h, h'⟩
      have h3 : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds h4] with s hs
        exact Real.smoothTransition.one_of_one_le (le_of_lt hs)
      rw [h3.deriv_eq, deriv_const]
  exact h2.exists_bound_of_continuous (h1.continuous_deriv le_rfl)

omit [FiniteDimensional ℝ E] in
/-- Cut-off functions whose gradients tend to zero in the metric. -/
theorem exists_cutoffs {ρ : E → ℝ} (hρ : ContDiff ℝ 1 ρ) (hρc : ∀ r, IsCompact {y | ρ y ≤ r})
    {C₀ : ℝ} (hρL : ∀ y v, |fderiv ℝ ρ y v| ≤ C₀ * ‖L y v‖) :
    ∃ (χ : ℕ → E → ℝ) (C : ℝ), 0 ≤ C ∧ (∀ n, ContDiff ℝ 1 (χ n) ∧ HasCompactSupport (χ n) ∧
      (∀ y, ‖χ n y‖ ≤ 1) ∧ ∀ y v, ‖fderiv ℝ (χ n) y v‖ ≤ C * (1 / ((n : ℝ) + 1)) * ‖L y v‖) ∧
      ∀ y, ∀ᶠ n in atTop, χ n y = 1 := by
  obtain ⟨B, hB⟩ := exists_bound_deriv_smoothTransition
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have h1 : ContDiff ℝ 1 Real.smoothTransition := by
    exact_mod_cast Real.smoothTransition.contDiff (n := 1)
  refine ⟨fun n y => Real.smoothTransition (2 - ρ y * (1 / ((n : ℝ) + 1))), B * |C₀|,
    mul_nonneg hB0 (abs_nonneg _), fun n => ⟨?_, ?_, fun y => ?_, fun y v => ?_⟩, fun y => ?_⟩
  · exact h1.comp (contDiff_const.sub (hρ.mul contDiff_const))
  · refine HasCompactSupport.intro (hρc (2 * ((n : ℝ) + 1))) fun y hy => ?_
    have h2 : 2 * ((n : ℝ) + 1) < ρ y := not_le.1 hy
    have h3 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    refine Real.smoothTransition.zero_of_nonpos ?_
    have h4 : 2 ≤ ρ y * (1 / ((n : ℝ) + 1)) := by
      rw [mul_one_div, le_div_iff₀ h3]
      exact h2.le
    linarith
  · rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · have h2 : HasFDerivAt ρ (fderiv ℝ ρ y) y := (hρ.differentiable one_ne_zero y).hasFDerivAt
    have h3 := (h2.mul_const (1 / ((n : ℝ) + 1))).const_sub 2
    have h4 : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition (2 - ρ y * (1 / ((n : ℝ) + 1))))
        (2 - ρ y * (1 / ((n : ℝ) + 1))) := (h1.differentiable one_ne_zero _).hasDerivAt
    have h5 := (h4.comp_hasFDerivAt y h3).fderiv
    have h6 : fderiv ℝ (fun y => Real.smoothTransition (2 - ρ y * (1 / ((n : ℝ) + 1)))) y v =
        deriv Real.smoothTransition (2 - ρ y * (1 / ((n : ℝ) + 1))) *
          (-(1 / ((n : ℝ) + 1) * fderiv ℝ ρ y v)) := by
      have h7 := congrArg (fun A : E →L[ℝ] ℝ => A v) h5
      exact h7
    have h8 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    have h9 : ‖fderiv ℝ ρ y v‖ ≤ |C₀| * ‖L y v‖ :=
      (hρL y v).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
    rw [h6, norm_mul, norm_neg, norm_mul, Real.norm_of_nonneg h8]
    calc ‖deriv Real.smoothTransition (2 - ρ y * (1 / ((n : ℝ) + 1)))‖ *
          (1 / ((n : ℝ) + 1) * ‖fderiv ℝ ρ y v‖)
        ≤ B * (1 / ((n : ℝ) + 1) * (|C₀| * ‖L y v‖)) :=
          mul_le_mul (hB _) (mul_le_mul_of_nonneg_left h9 h8) (by positivity) hB0
      _ = B * |C₀| * (1 / ((n : ℝ) + 1)) * ‖L y v‖ := by ring
  · obtain ⟨N, hN⟩ := exists_nat_ge (ρ y)
    filter_upwards [eventually_ge_atTop N] with n hn
    have h3 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h4 : (N : ℝ) ≤ n := by exact_mod_cast hn
    refine Real.smoothTransition.one_of_one_le ?_
    have h5 : ρ y * (1 / ((n : ℝ) + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one h3]
      linarith
    linarith

end Cutoff

section Stokes

/-- The adjugate of the inverse of a frame. -/
theorem adj_symm (B : E ≃L[ℝ] E) : Stokes.adj (B.symm : E →L[ℝ] E) =
    ((B : E →L[ℝ] E).det)⁻¹ • (B : E →L[ℝ] E) := by
  ext v
  have h1 : Stokes.adj (B.symm : E →L[ℝ] E) (B.symm (B v)) = (B.symm : E →L[ℝ] E).det • B v :=
    congrArg (fun A : E →L[ℝ] E => A (B v)) (Stokes.adj_comp_self (B.symm : E →L[ℝ] E))
  rw [B.symm_apply_apply, ContinuousLinearEquiv.det_coe_symm] at h1
  exact h1

/-- The pullback of a field, seen in the frames. -/
theorem frame_pull (L : E → E ≃L[ℝ] E) (Q ξ : E → E) (y : E) :
    L y (Stokes.pull Q ξ y) = (L y : E →L[ℝ] E).det • Stokes.adj (frameDeriv L Q y)
      (((L (Q y) : E →L[ℝ] E).det)⁻¹ • L (Q y) (ξ (Q y))) := by
  have h1 : fderiv ℝ Q y =
      (((L (Q y)).symm : E →L[ℝ] E).comp (frameDeriv L Q y)).comp (L y : E →L[ℝ] E) := by
    ext v
    change fderiv ℝ Q y v = (L (Q y)).symm (L (Q y) (fderiv ℝ Q y ((L y).symm (L y v))))
    rw [(L y).symm_apply_apply, (L (Q y)).symm_apply_apply]
  have h2 : Stokes.pull Q ξ y = Stokes.adj (L y : E →L[ℝ] E) (Stokes.adj (frameDeriv L Q y)
      (Stokes.adj ((L (Q y)).symm : E →L[ℝ] E) (ξ (Q y)))) := by
    rw [Stokes.pull, h1, Stokes.adj_comp, Stokes.adj_comp]
    rfl
  rw [h2, adj_symm]
  exact Stokes.apply_adj_apply (L y : E →L[ℝ] E) _

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Stokes' theorem on the whole space.** `M` bounds the minors of order `N - 1` of the derivative
in the frames. If `M` and the Jacobian are integrable over the preimage of the support of `ξ`, then the
integral of `d (Q^* ξ)` is zero. -/
theorem stokes_frames (hL : Continuous fun y => (L y : E →L[ℝ] E))
    (hp : ∀ y, 0 < (L y : E →L[ℝ] E).det) (hW : Stokes.WeakStokes μ) {ρ : E → ℝ}
    (hρ : ContDiff ℝ 1 ρ) (hρc : ∀ r, IsCompact {y | ρ y ≤ r}) {C₀ : ℝ}
    (hρL : ∀ y v, |fderiv ℝ ρ y v| ≤ C₀ * ‖L y v‖) {Q : E → E} (hQ : LocallyLipschitz Q)
    {M : E → ℝ} {C₁ : ℝ} (hM : ∀ y, ‖Stokes.adj (frameDeriv L Q y)‖ ≤ C₁ * M y) {A : Set E}
    (hA : MeasurableSet A)
    (hJA : IntegrableOn (fun y => (frameDeriv L Q y).det) (Q ⁻¹' A) (frameVol μ L))
    (hMA : IntegrableOn M (Q ⁻¹' A) (frameVol μ L)) {ξ : E → E} (hξ : ContDiff ℝ 1 ξ)
    (hξc : HasCompactSupport ξ) (hξA : tsupport ξ ⊆ A) :
    ∫ y, (frameDeriv L Q y).det * exactDensity L ξ (Q y) ∂frameVol μ L = 0 := by
  have hQm : Measurable Q := hQ.continuous.measurable
  obtain ⟨χ, C, hC0, hχ, hχ1⟩ := exists_cutoffs (L := L) hρ hρc hρL
  have hφc := continuous_exactDensity hL hp hξ
  obtain ⟨Cφ, hCφ⟩ := (hasCompactSupport_exactDensity (L := L) hξc).exists_bound_of_continuous hφc
  -- the integrand in the chart
  let f : E → ℝ := fun y => (fderiv ℝ Q y).det * Stokes.divergence ξ (Q y)
  have e1 : ∀ y, (L y : E →L[ℝ] E).det * ((frameDeriv L Q y).det * exactDensity L ξ (Q y)) = f y := by
    intro y
    change _ = (fderiv ℝ Q y).det * Stokes.divergence ξ (Q y)
    rw [← mul_assoc, det_mul_det_frameDeriv hp, mul_assoc, exactDensity,
      mul_inv_cancel_left₀ (hp (Q y)).ne']
  have hf : Integrable f μ := by
    have h1 := integrable_jac_mul hQm (measurable_det_frameDeriv hL hQ.continuous) hA hJA hφc.measurable
      hCφ fun z hz => exactDensity_eq_zero fun h => hz (hξA h)
    exact ((integrable_frameVol_iff hL hp).1 h1).congr (ae_of_all _ e1)
  rw [integral_frameVol hL hp, integral_congr_ae (ae_of_all _ e1)]
  have t1 : Tendsto (fun n => ∫ y, χ n y * f y ∂μ) atTop (𝓝 (∫ y, f y ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => ‖f y‖)
      (fun n => (hχ n).1.continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable) hf.norm
      (fun n => ae_of_all _ fun y => ?_) (ae_of_all _ fun y => ?_)
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) ((hχ n).2.2.1 y)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hχ1 y] with n hn
      rw [hn, one_mul]
  -- the field in the frame at the image point is bounded
  have hwc : Continuous fun z => ((L z : E →L[ℝ] E).det)⁻¹ • L z (ξ z) :=
    ((continuous_det_frame hL).inv₀ fun y => (hp y).ne').smul (hL.clm_apply hξ.continuous)
  have hw0 : ∀ z, z ∉ tsupport ξ → ((L z : E →L[ℝ] E).det)⁻¹ • L z (ξ z) = 0 := by
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport hz, map_zero, smul_zero]
  obtain ⟨B, hB⟩ := (HasCompactSupport.intro hξc.isCompact hw0).exists_bound_of_continuous hwc
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  let g : E → ℝ := fun y => B * C₁ * (Q ⁻¹' A).indicator (fun y => (L y : E →L[ℝ] E).det * M y) y
  have hg : Integrable g μ :=
    ((integrable_indicator_iff (hQm hA)).2 ((integrableOn_frameVol_iff hL hp _).1 hMA)).const_mul _
  have hgy : ∀ y, ‖L y (Stokes.pull Q ξ y)‖ ≤ g y := by
    intro y
    rw [frame_pull, norm_smul, Real.norm_of_nonneg (hp y).le]
    by_cases hy : Q y ∈ A
    · change _ ≤ B * C₁ * (Q ⁻¹' A).indicator (fun y => (L y : E →L[ℝ] E).det * M y) y
      rw [indicator_of_mem (show y ∈ Q ⁻¹' A from hy)]
      have h1 : ‖Stokes.adj (frameDeriv L Q y) (((L (Q y) : E →L[ℝ] E).det)⁻¹ • L (Q y) (ξ (Q y)))‖ ≤
          C₁ * M y * B :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hM y) (hB (Q y)) (norm_nonneg _) ((norm_nonneg _).trans (hM y)))
      calc (L y : E →L[ℝ] E).det *
            ‖Stokes.adj (frameDeriv L Q y) (((L (Q y) : E →L[ℝ] E).det)⁻¹ • L (Q y) (ξ (Q y)))‖
          ≤ (L y : E →L[ℝ] E).det * (C₁ * M y * B) := mul_le_mul_of_nonneg_left h1 (hp y).le
        _ = B * C₁ * ((L y : E →L[ℝ] E).det * M y) := by ring
    · change _ ≤ B * C₁ * (Q ⁻¹' A).indicator (fun y => (L y : E →L[ℝ] E).det * M y) y
      rw [indicator_of_notMem (show y ∉ Q ⁻¹' A from hy), hw0 (Q y) fun h => hy (hξA h), map_zero,
        norm_zero, mul_zero, mul_zero]
  have t2 : Tendsto (fun n => ∫ y, χ n y * f y ∂μ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (∫ y, g y ∂μ) * C * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((∫ y, g y ∂μ) * C)
      rwa [mul_zero] at h2
    refine squeeze_zero_norm (fun n => ?_) h1
    obtain ⟨-, -, h3⟩ := hW univ univ Q ξ (χ n) isOpen_univ isOpen_univ hQ.locallyLipschitzOn
      (mapsTo_univ _ _) hξ.contDiffOn (hχ n).1 (hχ n).2.1 (subset_univ _)
    change ‖∫ y, χ n y * ((fderiv ℝ Q y).det * Stokes.divergence ξ (Q y)) ∂μ‖ ≤ _
    rw [h3, norm_neg]
    have h4 : ∀ y, ‖fderiv ℝ (χ n) y (Stokes.pull Q ξ y)‖ ≤ C * (1 / ((n : ℝ) + 1)) * g y := by
      intro y
      have h5 : 0 ≤ C * (1 / ((n : ℝ) + 1)) := mul_nonneg hC0 (by positivity)
      exact ((hχ n).2.2.2 y _).trans (mul_le_mul_of_nonneg_left (hgy y) h5)
    refine (norm_integral_le_of_norm_le (hg.const_mul _) (ae_of_all _ h4)).trans (le_of_eq ?_)
    rw [integral_const_mul]
    ring
  exact tendsto_nhds_unique t1 t2

end Stokes

end QuaternionicCayleyMERigidity.Lib.Taut.Quotient
