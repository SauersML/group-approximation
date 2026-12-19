/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Deform.Bound
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# The natural map, and what happens where it preserves volume

The natural map `F` of a map `Ψ` of the boundary sends `y` to the barycentre of the image of the
visual measure of `y`. It is the deformation at the time `s = π / 2`. If its derivative at `y` is an
isometry, then the case of equality in the inequality of Cauchy and Schwarz says that the derivative
of `F` carries the gradient of the Busemann function of `b` to that of `Ψ b`, for almost all `b`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace HyperbolicLatticeCouplings.Lib.Taut.Deform

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {B : Type*} [MeasurableSpace B] {𝓗 : Space E B}

/-- The natural map of a map `Ψ` of the boundary. -/
noncomputable def natural (𝓑 : Barycentre 𝓗) (Ψ : B → B) (y : E) : E :=
  𝓑.bar ((𝓗.ν y).map Ψ)

/-- A measurable map of the boundary such that the images of the visual measures have no atoms. -/
structure Admissible (𝓗 : Space E B) (Ψ : B → B) : Prop where
  measurable : Measurable Ψ
  noAtoms : ∀ y, NullSingletonClass ((𝓗.ν y).map Ψ)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem mix_zero (Ψ : B → B) (y z : E) : mix 𝓗 Ψ (0, y, z) = 𝓗.ν y := by
  simp [mix]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem mix_pi_div_two (Ψ : B → B) (y z : E) :
    mix 𝓗 Ψ (Real.pi / 2, y, z) = (𝓗.ν z).map Ψ := by
  simp [mix]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem natural_eq (𝓑 : Barycentre 𝓗) (Ψ : B → B) (y z : E) :
    natural 𝓑 Ψ y = 𝓑.bar (mix 𝓗 Ψ (Real.pi / 2, z, y)) := by
  rw [mix_pi_div_two, natural]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem hasFDerivAt_natural (𝓑 : Barycentre 𝓗) {Ψ : B → B} (hΨ : Admissible 𝓗 Ψ) (y : E) :
    HasFDerivAt (natural 𝓑 Ψ)
      ((fderiv ℝ (fun p => 𝓑.bar (mix 𝓗 Ψ p)) (Real.pi / 2, y, y)).comp
        ((0 : E →L[ℝ] ℝ).prod
          ((0 : Lin E).prod (ContinuousLinearMap.id ℝ E)))) y := by
  have h1 : HasFDerivAt (fun p => 𝓑.bar (mix 𝓗 Ψ p))
      (fderiv ℝ (fun p => 𝓑.bar (mix 𝓗 Ψ p)) (Real.pi / 2, y, y)) (Real.pi / 2, y, y) :=
    (((𝓑.smooth Ψ hΨ.measurable hΨ.noAtoms).differentiable one_ne_zero) _).hasFDerivAt
  have h2 : HasFDerivAt (fun z : E => (Real.pi / 2, y, z))
      ((0 : E →L[ℝ] ℝ).prod ((0 : Lin E).prod (ContinuousLinearMap.id ℝ E))) y :=
    (hasFDerivAt_const (Real.pi / 2) y).prodMk ((hasFDerivAt_const y y).prodMk (hasFDerivAt_id y))
  have h3 : natural 𝓑 Ψ = (fun p => 𝓑.bar (mix 𝓗 Ψ p)) ∘ fun z : E => (Real.pi / 2, y, z) :=
    funext fun z => natural_eq 𝓑 Ψ z y
  rw [h3]
  exact HasFDerivAt.comp (f := fun z : E => (Real.pi / 2, y, z)) y h1 h2

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem contDiff_natural (𝓑 : Barycentre 𝓗) {Ψ : B → B} (hΨ : Admissible 𝓗 Ψ) :
    ContDiff ℝ 1 (natural 𝓑 Ψ) := by
  have h3 : natural 𝓑 Ψ = (fun p => 𝓑.bar (mix 𝓗 Ψ p)) ∘
      fun z : E => (Real.pi / 2, (0 : E), z) :=
    funext fun z => natural_eq 𝓑 Ψ z 0
  rw [h3]
  exact (𝓑.smooth Ψ hΨ.measurable hΨ.noAtoms).comp
    (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The formula (2.1) for the natural map, in frames. -/
theorem inner_K_frameDeriv_natural (𝓑 : Barycentre 𝓗) {Ψ : B → B} (hΨ : Admissible 𝓗 Ψ)
    (y v w : E) :
    ⟪𝓑.K ((𝓗.ν y).map Ψ) (natural 𝓑 Ψ y) (frameDeriv 𝓗.L (natural 𝓑 Ψ) y v), w⟫ =
      𝓗.h * ∫ b, ⟪𝓗.u (Ψ b) (natural 𝓑 Ψ y), w⟫ * ⟪𝓗.u b y, v⟫ ∂𝓗.ν y := by
  have h1 : ⟪𝓑.K (mix 𝓗 Ψ (Real.pi / 2, y, y)) (𝓑.bar (mix 𝓗 Ψ (Real.pi / 2, y, y)))
      (𝓗.L (𝓑.bar (mix 𝓗 Ψ (Real.pi / 2, y, y)))
        (fderiv ℝ (fun p => 𝓑.bar (mix 𝓗 Ψ p)) (Real.pi / 2, y, y)
          (0, 0, (𝓗.L y).symm v))), w⟫ =
      Real.cos (Real.pi / 2) ^ 2 * (𝓗.h * ∫ b, ⟪𝓗.u b (𝓑.bar (mix 𝓗 Ψ (Real.pi / 2, y, y))), w⟫ *
        ⟪𝓗.u b y, 𝓗.L y 0⟫ ∂𝓗.ν y) +
      Real.sin (Real.pi / 2) ^ 2 * (𝓗.h *
        ∫ b, ⟪𝓗.u (Ψ b) (𝓑.bar (mix 𝓗 Ψ (Real.pi / 2, y, y))), w⟫ *
          ⟪𝓗.u b y, 𝓗.L y ((𝓗.L y).symm v)⟫ ∂𝓗.ν y) :=
    𝓑.deriv Ψ hΨ.measurable hΨ.noAtoms (Real.pi / 2, y, y) 0 ((𝓗.L y).symm v) w
  have h2 : fderiv ℝ (natural 𝓑 Ψ) y ((𝓗.L y).symm v) =
      fderiv ℝ (fun p => 𝓑.bar (mix 𝓗 Ψ p)) (Real.pi / 2, y, y) (0, 0, (𝓗.L y).symm v) := by
    rw [(hasFDerivAt_natural 𝓑 hΨ y).fderiv]
    rfl
  rw [← h2, mix_pi_div_two, ContinuousLinearEquiv.apply_symm_apply, Real.cos_pi_div_two,
    Real.sin_pi_div_two] at h1
  have h3 : 𝓑.bar ((𝓗.ν y).map Ψ) = natural 𝓑 Ψ y := rfl
  rw [h3] at h1
  rw [frameDeriv_apply, h1]
  ring

/-- **Equality in the inequality of Cauchy and Schwarz.** Where the derivative of the natural map is
an isometry, it carries gradients of Busemann functions to such gradients. -/
theorem transport_ae (𝓑 : Barycentre 𝓗) {Ψ : B → B} (hΨ : Admissible 𝓗 Ψ) (y : E)
    (hiso : ∀ v, ‖frameDeriv 𝓗.L (natural 𝓑 Ψ) y v‖ = ‖v‖) :
    ∀ᵐ b ∂𝓗.ν y, ∀ v, ⟪𝓗.u (Ψ b) (natural 𝓑 Ψ y), frameDeriv 𝓗.L (natural 𝓑 Ψ) y v⟫ =
      ⟪𝓗.u b y, v⟫ := by
  haveI := 𝓗.prob y
  haveI : IsProbabilityMeasure ((𝓗.ν y).map Ψ) :=
    Measure.isProbabilityMeasure_map hΨ.measurable.aemeasurable
  obtain ⟨q, hq⟩ : ∃ q, q = natural 𝓑 Ψ y := ⟨_, rfl⟩
  let D : E →ₗᵢ[ℝ] E := ⟨(frameDeriv 𝓗.L (natural 𝓑 Ψ) y).toLinearMap, hiso⟩
  let U : E ≃ₗᵢ[ℝ] E := D.toLinearIsometryEquiv rfl
  have hU : ∀ v, U v = frameDeriv 𝓗.L (natural 𝓑 Ψ) y v :=
    fun v => congrFun (D.coe_toLinearIsometryEquiv rfl) v
  let e := stdOrthonormalBasis ℝ E
  have m1 : Measurable fun b => 𝓗.u (Ψ b) q := (𝓗.u_meas q).comp hΨ.measurable
  have m2 : Measurable fun b => U.symm (𝓗.u (Ψ b) q) := U.symm.continuous.measurable.comp m1
  have n1 : ∀ b, ‖U.symm (𝓗.u (Ψ b) q)‖ = 1 := fun b => by
    rw [LinearIsometryEquiv.norm_map, 𝓗.norm_u]
  have n2 : ∀ b, ‖𝓗.u b y‖ = 1 := fun b => 𝓗.norm_u b y
  have ha : ∀ b v, ⟪U.symm (𝓗.u (Ψ b) q), v⟫ = ⟪𝓗.u (Ψ b) q, U v⟫ := fun b v => by
    rw [← U.inner_map_map (U.symm (𝓗.u (Ψ b) q)) v, LinearIsometryEquiv.apply_symm_apply]
  -- the mean of the inner product is the trace of `K`, divided by the entropy
  have h1 : ∫ b, ⟪U.symm (𝓗.u (Ψ b) q), 𝓗.u b y⟫ ∂𝓗.ν y = 1 := by
    have h2 : ∀ b, ⟪U.symm (𝓗.u (Ψ b) q), 𝓗.u b y⟫ =
        ∑ i, ⟪𝓗.u (Ψ b) q, U (e i)⟫ * ⟪𝓗.u b y, e i⟫ := fun b => by
      rw [← e.sum_inner_mul_inner (U.symm (𝓗.u (Ψ b) q)) (𝓗.u b y)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ha, real_inner_comm (𝓗.u b y) (e i)]
    have h3 : ∀ i, 𝓗.h * ∫ b, ⟪𝓗.u (Ψ b) q, U (e i)⟫ * ⟪𝓗.u b y, e i⟫ ∂𝓗.ν y =
        ⟪(e.map U) i, 𝓑.K ((𝓗.ν y).map Ψ) q ((e.map U) i)⟫ := fun i => by
      rw [OrthonormalBasis.map_apply, real_inner_comm, hq, hU,
        inner_K_frameDeriv_natural 𝓑 hΨ y (e i)]
    have h4 : 𝓗.h * ∫ b, ⟪U.symm (𝓗.u (Ψ b) q), 𝓗.u b y⟫ ∂𝓗.ν y = 𝓗.h := by
      rw [integral_congr_ae (Filter.Eventually.of_forall h2), integral_finsetSum _ fun i _ =>
        integrable_inner_mul (𝓗.ν y) m1 (𝓗.u_meas y) (fun _ => (𝓗.norm_u _ _).le)
          (fun _ => (𝓗.norm_u _ _).le) (e i) (U (e i)), Finset.mul_sum,
        Finset.sum_congr rfl fun i _ => h3 i]
      have h5 := LinearMap.trace_eq_sum_inner
        (𝓑.K ((𝓗.ν y).map Ψ) q : E →ₗ[ℝ] E) (e.map U)
      rw [𝓑.K_trace] at h5
      exact h5.symm
    exact mul_left_cancel₀ 𝓗.h_pos.ne' (h4.trans (mul_one _).symm)
  have i1 : Integrable (fun b => ⟪U.symm (𝓗.u (Ψ b) q), 𝓗.u b y⟫) (𝓗.ν y) := by
    refine integrable_of_bounded (m2.inner (𝓗.u_meas y)) (C := 1) fun b => ?_
    have h := abs_real_inner_le_norm (U.symm (𝓗.u (Ψ b) q)) (𝓗.u b y)
    rwa [n1, n2, one_mul] at h
  have h6 : ∫ b, (1 - ⟪U.symm (𝓗.u (Ψ b) q), 𝓗.u b y⟫) ∂𝓗.ν y = 0 := by
    rw [integral_sub (integrable_const _) i1, h1]
    simp
  have h7 : 0 ≤ᵐ[𝓗.ν y] fun b => 1 - ⟪U.symm (𝓗.u (Ψ b) q), 𝓗.u b y⟫ :=
    Filter.Eventually.of_forall fun b => by
      have h := real_inner_le_norm (U.symm (𝓗.u (Ψ b) q)) (𝓗.u b y)
      rw [n1, n2, one_mul] at h
      exact sub_nonneg.2 h
  have h8 := (integral_eq_zero_iff_of_nonneg_ae h7 ((integrable_const _).sub i1)).1 h6
  filter_upwards [h8] with b hb v
  have h9 : ⟪U.symm (𝓗.u (Ψ b) q), 𝓗.u b y⟫ = 1 := by
    have h : 1 - ⟪U.symm (𝓗.u (Ψ b) q), 𝓗.u b y⟫ = 0 := hb
    linarith
  have h10 : U.symm (𝓗.u (Ψ b) q) = 𝓗.u b y :=
    (inner_eq_one_iff_of_norm_eq_one (n1 b) (n2 b)).1 h9
  rw [← hU, ← hq, ← ha, h10]

/-- The same for all points at once: for almost all `b` the derivative of the natural map carries
the gradient of the Busemann function of `b` to that of `Ψ b`, at every point. -/
theorem transport (𝓑 : Barycentre 𝓗) {Ψ : B → B} (hΨ : Admissible 𝓗 Ψ)
    (hiso : ∀ y v, ‖frameDeriv 𝓗.L (natural 𝓑 Ψ) y v‖ = ‖v‖) :
    ∀ᵐ b ∂𝓗.ν 0, ∀ y v, ⟪𝓗.u (Ψ b) (natural 𝓑 Ψ y),
      𝓗.L (natural 𝓑 Ψ y) (fderiv ℝ (natural 𝓑 Ψ) y v)⟫ = ⟪𝓗.u b y, 𝓗.L y v⟫ := by
  obtain ⟨s, hs, hd⟩ := TopologicalSpace.exists_countable_dense E
  have h1 : ∀ᵐ b ∂𝓗.ν 0, ∀ y ∈ s, ∀ v, ⟪𝓗.u (Ψ b) (natural 𝓑 Ψ y),
      frameDeriv 𝓗.L (natural 𝓑 Ψ) y v⟫ = ⟪𝓗.u b y, v⟫ :=
    (ae_ball_iff hs).2 fun y _ => (𝓗.ac 0 y).ae_le (transport_ae 𝓑 hΨ y (hiso y))
  have hc := contDiff_natural 𝓑 hΨ
  have hc' : Continuous (fderiv ℝ (natural 𝓑 Ψ)) := hc.continuous_fderiv one_ne_zero
  filter_upwards [h1] with b hb y v
  have h2 : Continuous fun y => ⟪𝓗.u (Ψ b) (natural 𝓑 Ψ y),
      𝓗.L (natural 𝓑 Ψ y) (fderiv ℝ (natural 𝓑 Ψ) y v)⟫ :=
    ((𝓗.u_cont (Ψ b)).comp hc.continuous).inner
      ((𝓗.L_cont.comp hc.continuous).clm_apply (hc'.clm_apply continuous_const))
  have h3 : Continuous fun y => ⟪𝓗.u b y, 𝓗.L y v⟫ :=
    (𝓗.u_cont b).inner (𝓗.L_cont.clm_apply continuous_const)
  refine congrFun (Continuous.ext_on hd h2 h3 fun y hy => ?_) y
  have h4 := hb y hy (𝓗.L y v)
  rwa [frameDeriv_apply, ContinuousLinearEquiv.symm_apply_apply] at h4

end HyperbolicLatticeCouplings.Lib.Taut.Deform
