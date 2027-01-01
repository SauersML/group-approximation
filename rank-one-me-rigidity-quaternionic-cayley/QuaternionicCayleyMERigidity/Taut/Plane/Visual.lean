/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Model.Polar
public import QuaternionicCayleyMERigidity.Taut.Plane.Frame
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Topology.TietzeExtension

set_option autoImplicit false

/-!
# The visual measures

`vis0 E` is the surface measure of the unit sphere, divided by its total mass. The measure seen from
`y` is `M.lines.visual (vis0 E) h y`, with the density `exp (-h β_ξ(y))` and `h = N + δ - 2`, where
`N` is the dimension of the space and `δ` the dimension of the lines. The main result is
`map_bd_visual`: the motion that takes `y` to the centre carries the measure seen from `y` to the
measure seen from the centre.

As in the construction of S. J. Patterson and D. Sullivan, the measures on the sphere are limits of
measures on the ball. These have the density `2 s (1 - ‖x‖²) ^ (s - 1)`, `s → 0`, and their change
under a motion is known from its determinant (`integral_peak_mot`).
-/

@[expose] public section

open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace QuaternionicCayleyMERigidity.Lib.Taut.Plane

section Surface

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The surface measure of the unit sphere, divided by its total mass. -/
noncomputable def vis0 : Measure (Bary.Boundary E) := (sph E univ)⁻¹ • sph E

variable {E}

/-- A nonempty open set of the sphere has positive measure. -/
theorem vis0_ne_zero_of_isOpen {U : Set (Bary.Boundary E)} (hU : IsOpen U) (hne : U.Nonempty) :
    vis0 E U ≠ 0 := by
  intro h
  rw [vis0, Measure.smul_apply, smul_eq_mul, mul_eq_zero, ENNReal.inv_eq_zero] at h
  exact h.elim (measure_ne_top _ _) (hU.measure_ne_zero _ hne)

variable (hN : 2 ≤ Module.finrank ℝ E)

include hN

theorem sph_univ_ne_zero' : sph E univ ≠ 0 := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  rw [Ne, Measure.measure_univ_eq_zero]
  exact Measure.toSphere_ne_zero volume

theorem isProbabilityMeasure_vis0 : IsProbabilityMeasure (vis0 E) := ⟨by
  rw [vis0, Measure.smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel (sph_univ_ne_zero' hN) (measure_ne_top _ _)]⟩

open scoped Pointwise in
theorem vis0_singleton (ζ : Bary.Boundary E) : vis0 E {ζ} = 0 := by
  have h1 : sph E {ζ} = 0 := by
    change (volume : Measure E).toSphere {ζ} = 0
    rw [Measure.toSphere_apply' _ (measurableSet_singleton _)]
    have h3 : Ioo (0 : ℝ) 1 • ((↑) '' ({ζ} : Set (sphere (0 : E) 1)) : Set E) ⊆
        (Submodule.span ℝ {(ζ : E)} : Set E) := by
      rintro _ ⟨r, -, _, ⟨η, rfl, rfl⟩, rfl⟩
      exact Submodule.smul_mem _ r (Submodule.mem_span_singleton_self _)
    have h4 : (volume : Measure E) (Submodule.span ℝ {(ζ : E)} : Set E) = 0 := by
      refine Measure.addHaar_submodule _ _ fun h5 => ?_
      have h7 : (ζ : E) ≠ 0 := by
        rw [← norm_ne_zero_iff, norm_eq_of_mem_sphere ζ]
        exact one_ne_zero
      have h6 := finrank_span_singleton (K := ℝ) h7
      rw [h5, finrank_top] at h6
      omega
    rw [measure_mono_null h3 h4, mul_zero]
  rw [vis0, Measure.smul_apply, h1, smul_zero]

/-- The second moments at the centre. -/
theorem integral_inner_sq_vis0 (v : E) :
    ∫ ξ : Bary.Boundary E, ⟪(ξ : E), v⟫ ^ 2 ∂vis0 E = ‖v‖ ^ 2 / Module.finrank ℝ E := by
  have h1 := integral_sph_inner_sq hN v
  have h2 : (sph E).real univ ≠ 0 :=
    (ENNReal.toReal_ne_zero).2 ⟨sph_univ_ne_zero' hN, measure_ne_top _ _⟩
  have h3 : (Module.finrank ℝ E : ℝ) ≠ 0 := by
    have : Module.finrank ℝ E ≠ 0 := by omega
    exact_mod_cast this
  rw [vis0, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  change ((sph E).real univ)⁻¹ * _ = _
  field_simp
  linarith

end Surface

namespace Model

variable {E W V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {M : Model E W V} {x y : E}

variable (M) in
/-- The Busemann function of `x`, for all `x` in the closed ball. -/
noncomputable def ell (y x : E) : ℝ := (Real.log (M.q y x) - Real.log (1 - ‖y‖ ^ 2)) / 2

theorem ell_eq (ξ : Bary.Boundary E) (y : E) : M.ell y ξ = M.lines.busemann ξ y := by
  rw [busemann_eq, ell, M.q_comm]

theorem continuousOn_ell (hy : ‖y‖ < 1) : ContinuousOn (M.ell y) (closedBall 0 1) := by
  have h1 : Continuous fun x => M.q y x :=
    M.continuous_q.comp (f := fun x : E => (y, x)) (by fun_prop)
  exact ((h1.continuousOn.log fun x hx =>
    (M.q_pos hy (mem_closedBall_zero_iff.1 hx)).ne').sub continuousOn_const).div_const 2

theorem continuous_busemann_left (hy : ‖y‖ < 1) :
    Continuous fun ξ : Bary.Boundary E => M.lines.busemann ξ y := by
  simp only [← ell_eq]
  exact (continuousOn_ell hy).comp_continuous continuous_subtype_val
    fun ξ => sphere_subset_closedBall ξ.2

omit [InnerProductSpace ℝ E] in
theorem one_sub_sq_pos' {x : E} (hx : ‖x‖ < 1) : 0 < 1 - ‖x‖ ^ 2 := by
  nlinarith [norm_nonneg x]

theorem mot_injOn (hy : ‖y‖ < 1) : InjOn (M.mot y) (ball 0 1) := fun p hp r hr h => by
  rw [← mot_inv_mot (M := M) hy (mem_ball_zero_iff.1 hp).le, h,
    mot_inv_mot hy (mem_ball_zero_iff.1 hr).le]

theorem mot_image (hy : ‖y‖ < 1) : M.mot y '' ball 0 1 = ball 0 1 := by
  refine Subset.antisymm ?_ fun p hp => ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact mem_ball_zero_iff.2 (norm_mot_lt hy (mem_ball_zero_iff.1 hp))
  · exact ⟨M.mot (M.mot y 0) p, mem_ball_zero_iff.2 (norm_mot_lt (norm_mot_zero hy)
      (mem_ball_zero_iff.1 hp)), mot_mot_inv hy (mem_ball_zero_iff.1 hp).le⟩

variable [FiniteDimensional ℝ E] {δ : ℕ} {h : ℝ}

theorem abs_det_mot (hδ : ∀ ξ : Bary.Boundary E,
    LinearMap.trace ℝ E (M.lines.proj ξ : E →ₗ[ℝ] E) = δ) (hy : ‖y‖ < 1) (hx : ‖x‖ < 1) :
    |(fderiv ℝ (M.mot y) x).det| = Real.exp (-((Module.finrank ℝ E + δ) * M.ell y x)) := by
  have h1 := det_sq_mot (M := M) hδ hy hx
  have hu := one_sub_sq_pos' hy
  have hq := M.q_pos hy hx.le
  have h2 : (fderiv ℝ (M.mot y) x).det ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, zero_mul] at h1
    exact (pow_pos hu _).ne h1
  have h3 := congrArg Real.log h1
  rw [Real.log_mul (pow_ne_zero 2 h2) (pow_pos hq _).ne', Real.log_pow, Real.log_pow,
    Real.log_pow] at h3
  rw [← Real.exp_log (abs_pos.2 h2), Real.log_abs, ell]
  congr 1
  push_cast at h3
  linarith

variable [MeasurableSpace E] [BorelSpace E]

/-- The change of the measures on the ball under the motions. -/
theorem integral_peak_mot (hδ : ∀ ξ : Bary.Boundary E,
    LinearMap.trace ℝ E (M.lines.proj ξ : E →ₗ[ℝ] E) = δ) (hh : h = Module.finrank ℝ E + δ - 2)
    (hy : ‖y‖ < 1) (F : E → ℝ) (s : ℝ) :
    ∫ x in ball (0 : E) 1, F (M.mot y x) * Real.exp (-((h + 2 * s) * M.ell y x)) * peak s ‖x‖ =
      ∫ x in ball (0 : E) 1, F x * peak s ‖x‖ := by
  have h1 : ∫ x in M.mot y '' ball (0 : E) 1, F x * peak s ‖x‖ =
      ∫ x in ball (0 : E) 1, |(fderiv ℝ (M.mot y) x).det| *
        (F (M.mot y x) * peak s ‖M.mot y x‖) :=
    integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure E)
      measurableSet_ball (fun x hx =>
        (hasFDerivAt_mot (M := M) hy (mem_ball_zero_iff.1 hx)).hasFDerivWithinAt) (mot_injOn hy)
      fun x => F x * peak s ‖x‖
  rw [mot_image hy] at h1
  rw [h1]
  refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
  have hx' : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
  have ha := one_sub_sq_pos' hx'
  have hb := one_sub_sq_pos' (norm_mot_lt (M := M) hy hx')
  have hq := M.q_pos hy hx'.le
  have h2 : Real.log (1 - ‖M.mot y x‖ ^ 2) = Real.log (1 - ‖x‖ ^ 2) - 2 * M.ell y x := by
    have h3 := congrArg Real.log (one_sub_norm_mot (M := M) hy hx'.le)
    rw [Real.log_mul hb.ne' hq.ne', Real.log_mul (one_sub_sq_pos' hy).ne' ha.ne'] at h3
    rw [ell]
    linarith
  change F (M.mot y x) * Real.exp (-((h + 2 * s) * M.ell y x)) * peak s ‖x‖ =
    |(fderiv ℝ (M.mot y) x).det| * (F (M.mot y x) * peak s ‖M.mot y x‖)
  rw [abs_det_mot hδ hy hx', peak, peak, Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb, h2, hh]
  have h4 : Real.exp (-((Module.finrank ℝ E + δ - 2 + 2 * s) * M.ell y x)) *
      Real.exp (Real.log (1 - ‖x‖ ^ 2) * (s - 1)) =
      Real.exp (-((Module.finrank ℝ E + δ) * M.ell y x)) *
      Real.exp ((Real.log (1 - ‖x‖ ^ 2) - 2 * M.ell y x) * (s - 1)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  linear_combination (F (M.mot y x) * (2 * s)) * h4

/-- The change of variables on the sphere. -/
theorem integral_sph_mot (hN : 2 ≤ Module.finrank ℝ E) (hδ : ∀ ξ : Bary.Boundary E,
    LinearMap.trace ℝ E (M.lines.proj ξ : E →ₗ[ℝ] E) = δ) (hh : h = Module.finrank ℝ E + δ - 2)
    (hy : ‖y‖ < 1) {F : E → ℝ} (hF : ContinuousOn F (closedBall 0 1)) :
    ∫ ξ, F (M.mot y (ξ : E)) * Real.exp (-(h * M.ell y (ξ : E))) ∂sph E =
      ∫ ξ, F (ξ : E) ∂sph E := by
  have hmaps : MapsTo (M.mot y) (closedBall 0 1) (closedBall 0 1) := fun x hx =>
    mem_closedBall_zero_iff.2 (norm_mot_le hy (mem_closedBall_zero_iff.1 hx))
  have hl := continuousOn_ell (M := M) hy
  have hFg : ContinuousOn (fun x : E => F (M.mot y x)) (closedBall 0 1) :=
    hF.comp (continuousOn_mot hy) hmaps
  have hc : ∀ c : ℝ, ContinuousOn
      (fun x : E => F (M.mot y x) * Real.exp (-(c * M.ell y x))) (closedBall 0 1) :=
    fun c => hFg.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hl).neg)
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hl
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn (hc h)
  have ht1 : Tendsto (fun k => 2 * par k * L) atTop (𝓝 0) := by
    simpa using (tendsto_par.const_mul 2).mul_const L
  have ht2 : Tendsto (fun k => C * (2 * (2 * par k * L))) atTop (𝓝 0) := by
    simpa using (ht1.const_mul 2).const_mul C
  have h1 := tendsto_integral_peak_of_uniform hN (hc h)
    (F := fun k x => F (M.mot y x) * Real.exp (-((h + 2 * par k) * M.ell y x)))
    (fun k => hc _) ht2 (by
      filter_upwards [ht1.eventually_lt_const zero_lt_one] with k hk x hx
      have hp := par_pos k
      have h3 : |2 * par k * M.ell y x| ≤ 2 * par k * L := by
        rw [abs_mul, abs_of_nonneg (by linarith)]
        exact mul_le_mul_of_nonneg_left (hL x hx) (by linarith)
      have h4 : |Real.exp (-(2 * par k * M.ell y x)) - 1| ≤ 2 * (2 * par k * L) := by
        refine (Real.abs_exp_sub_one_le ?_).trans ?_
        · rw [abs_neg]
          exact h3.trans hk.le
        · rw [abs_neg]
          linarith
      have h5 : F (M.mot y x) * Real.exp (-((h + 2 * par k) * M.ell y x)) -
          F (M.mot y x) * Real.exp (-(h * M.ell y x)) =
          F (M.mot y x) * Real.exp (-(h * M.ell y x)) *
            (Real.exp (-(2 * par k * M.ell y x)) - 1) := by
        have h6 : Real.exp (-((h + 2 * par k) * M.ell y x)) =
            Real.exp (-(h * M.ell y x)) * Real.exp (-(2 * par k * M.ell y x)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [h6]
        ring
      rw [h5, abs_mul]
      exact mul_le_mul (hC x hx) h4 (abs_nonneg _) ((norm_nonneg _).trans (hC x hx)))
  have h2 := tendsto_integral_peak hN hF
  exact tendsto_nhds_unique h1
    (h2.congr fun k => (integral_peak_mot hδ hh hy F (par k)).symm)

/-! ### The measure seen from a point -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_exp_busemann (h : ℝ) (hy : ‖y‖ < 1) :
    Continuous fun ξ : Bary.Boundary E => Real.exp (-h * M.lines.busemann ξ y) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_busemann_left hy))

theorem integral_visual (h : ℝ) (hy : ‖y‖ < 1) (f : Bary.Boundary E → ℝ) :
    ∫ ξ, f ξ ∂(M.lines.visual (vis0 E) h y) =
      ∫ ξ, Real.exp (-h * M.lines.busemann ξ y) * f ξ ∂(vis0 E) := by
  have h1 : (fun ξ : Bary.Boundary E => ENNReal.ofReal (Real.exp (-h * M.lines.busemann ξ y))) =
      fun ξ => ((Real.toNNReal (Real.exp (-h * M.lines.busemann ξ y)) : NNReal) : ℝ≥0∞) := rfl
  have hm : Measurable fun ξ : Bary.Boundary E =>
      Real.toNNReal (Real.exp (-h * M.lines.busemann ξ y)) :=
    (continuous_real_toNNReal.comp (continuous_exp_busemann h hy)).measurable
  rw [Bary.Lines.visual, h1, integral_withDensity_eq_integral_smul hm]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  change Real.toNNReal (Real.exp _) • f ξ = _
  rw [NNReal.smul_def, Real.coe_toNNReal _ (Real.exp_pos _).le, smul_eq_mul]

theorem isFiniteMeasure_visual (hN : 2 ≤ Module.finrank ℝ E) (h : ℝ) (hy : ‖y‖ < 1) :
    IsFiniteMeasure (M.lines.visual (vis0 E) h y) := by
  haveI := isProbabilityMeasure_vis0 hN
  have hi : Integrable (fun ξ : Bary.Boundary E => Real.exp (-h * M.lines.busemann ξ y))
      (vis0 E) := (continuous_exp_busemann h hy).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  exact isFiniteMeasure_withDensity_ofReal hi.2

/-- **The motion that takes `y` to the centre carries the measure seen from `y` to the measure seen
from the centre.** -/
theorem map_bd_visual (hN : 2 ≤ Module.finrank ℝ E) (hδ : ∀ ξ : Bary.Boundary E,
    LinearMap.trace ℝ E (M.lines.proj ξ : E →ₗ[ℝ] E) = δ) (hh : h = Module.finrank ℝ E + δ - 2)
    (hy : ‖y‖ < 1) :
    (M.lines.visual (vis0 E) h y).map (bd (M := M) hy) = vis0 E := by
  haveI := isProbabilityMeasure_vis0 hN
  haveI := isFiniteMeasure_visual (M := M) hN h hy
  haveI : IsFiniteMeasure ((M.lines.visual (vis0 E) h y).map (bd (M := M) hy)) :=
    Measure.isFiniteMeasure_map _ _
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun Φ => ?_
  obtain ⟨Ψ, -, hΨ⟩ := Φ.exists_extension_norm_eq_of_isClosedEmbedding
    (isClosed_sphere (x := (0 : E)) (ε := 1)).isClosedEmbedding_subtypeVal
  have hΨ' : ∀ ξ : Bary.Boundary E, Ψ (ξ : E) = Φ ξ := fun ξ => congrFun hΨ ξ
  have h2 := integral_sph_mot hN hδ hh hy Ψ.continuous.continuousOn
  rw [integral_map (bd (M := M) hy).measurable.aemeasurable Φ.continuous.aestronglyMeasurable,
    integral_visual h hy, vis0, integral_smul_measure, integral_smul_measure]
  congr 1
  refine Eq.trans ?_ (h2.trans ?_)
  · refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    change Real.exp (-h * M.lines.busemann ξ y) * Φ (bd (M := M) hy ξ) =
      Ψ (M.mot y ξ) * Real.exp (-(h * M.ell y ξ))
    rw [← hΨ', coe_bd, ell_eq, neg_mul, mul_comm]
  · exact integral_congr_ae (Eventually.of_forall hΨ')

theorem isProbabilityMeasure_visual (hN : 2 ≤ Module.finrank ℝ E) (hδ : ∀ ξ : Bary.Boundary E,
    LinearMap.trace ℝ E (M.lines.proj ξ : E →ₗ[ℝ] E) = δ) (hh : h = Module.finrank ℝ E + δ - 2)
    (hy : ‖y‖ < 1) : IsProbabilityMeasure (M.lines.visual (vis0 E) h y) := by
  haveI := isProbabilityMeasure_vis0 hN
  have h1 := map_bd_visual (M := M) hN hδ hh hy
  refine ⟨?_⟩
  have h2 : (M.lines.visual (vis0 E) h y).map (bd (M := M) hy) univ = 1 := by
    rw [h1]
    exact measure_univ
  rwa [Measure.map_apply (bd (M := M) hy).measurable MeasurableSet.univ, preimage_univ] at h2

theorem visual_absolutelyContinuous (h : ℝ) (y : E) {z : E} (hz : ‖z‖ < 1) :
    M.lines.visual (vis0 E) h y ≪ M.lines.visual (vis0 E) h z := by
  refine (withDensity_absolutelyContinuous _ _).trans ?_
  refine withDensity_absolutelyContinuous' (ENNReal.measurable_ofReal.comp
    (continuous_exp_busemann h hz).measurable).aemeasurable (Eventually.of_forall fun ξ => ?_)
  exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'

theorem vis0_absolutelyContinuous (h : ℝ) (hy : ‖y‖ < 1) :
    vis0 E ≪ M.lines.visual (vis0 E) h y := by
  refine withDensity_absolutelyContinuous' (ENNReal.measurable_ofReal.comp
    (continuous_exp_busemann h hy).measurable).aemeasurable (Eventually.of_forall fun ξ => ?_)
  exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'

theorem visual_ne_zero_of_isOpen (h : ℝ) (hy : ‖y‖ < 1) {U : Set (Bary.Boundary E)}
    (hU : IsOpen U) (hne : U.Nonempty) :
    M.lines.visual (vis0 E) h y U ≠ 0 := fun h0 =>
  vis0_ne_zero_of_isOpen hU hne (vis0_absolutelyContinuous h hy h0)

theorem visual_singleton (hN : 2 ≤ Module.finrank ℝ E) (h : ℝ) (y : E) (ξ : Bary.Boundary E) :
    M.lines.visual (vis0 E) h y {ξ} = 0 :=
  withDensity_absolutelyContinuous _ _ (vis0_singleton hN ξ)

/-- The second moments at every point. -/
theorem integral_inner_sq_visual (hN : 2 ≤ Module.finrank ℝ E) (hδ : ∀ ξ : Bary.Boundary E,
    LinearMap.trace ℝ E (M.lines.proj ξ : E →ₗ[ℝ] E) = δ) (hh : h = Module.finrank ℝ E + δ - 2)
    (hy : ‖y‖ < 1) (v : E) :
    ∫ ξ : Bary.Boundary E, ⟪M.mot y ξ, v⟫ ^ 2 ∂(M.lines.visual (vis0 E) h y) =
      ‖v‖ ^ 2 / Module.finrank ℝ E := by
  have hc : Continuous fun ξ : Bary.Boundary E => ⟪(ξ : E), v⟫ ^ 2 := by fun_prop
  have h1 := integral_map (μ := M.lines.visual (vis0 E) h y)
    (bd (M := M) hy).measurable.aemeasurable hc.aestronglyMeasurable
  rw [map_bd_visual hN hδ hh hy, integral_inner_sq_vis0 hN v] at h1
  exact h1.symm

end Model

end QuaternionicCayleyMERigidity.Lib.Taut.Plane
