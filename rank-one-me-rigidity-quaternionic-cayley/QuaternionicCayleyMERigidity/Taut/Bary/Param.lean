/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Bary.Busemann
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false

/-!
# Integrals of families of functions that depend smoothly on a parameter

`SmoothFamily.contDiffOn_integral`: the integral of a family with locally bounded derivatives is
continuously differentiable. The families used here are Busemann functions and their gradients
(`smoothFamily_comp`), and products with densities (`SmoothFamily.smul_prod`).
-/

@[expose] public section

open MeasureTheory Metric Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ENNReal

namespace QuaternionicCayleyMERigidity.Lib.Taut.Bary

section General

variable {E F W Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace Z]
  {lam : Measure Z}

namespace SmoothFamily

variable {U : Set E} {f : E → Z → W} {f' : E → Z → E →L[ℝ] W}

theorem integrable [IsFiniteMeasure lam] (h : SmoothFamily lam U f f') {p : E} (hp : p ∈ U) :
    Integrable (f p) lam := by
  obtain ⟨C, hC⟩ := h.bounded p hp
  have hC' := hC.self_of_nhds
  exact Integrable.of_bound (h.measurable p hp) C (ae_of_all _ fun z => (hC' z).1)

theorem integrable_deriv [IsFiniteMeasure lam] (h : SmoothFamily lam U f f') {p : E}
    (hp : p ∈ U) : Integrable (f' p) lam := by
  obtain ⟨C, hC⟩ := h.bounded p hp
  have hC' := hC.self_of_nhds
  exact Integrable.of_bound (h.measurable_deriv p hp) C (ae_of_all _ fun z => (hC' z).2)

theorem hasFDerivAt_integral [IsFiniteMeasure lam] (h : SmoothFamily lam U f f') {p : E}
    (hp : p ∈ U) : HasFDerivAt (fun p => ∫ z, f p z ∂lam) (∫ z, f' p z ∂lam) p := by
  obtain ⟨C, hC⟩ := h.bounded p hp
  have hs : {q | q ∈ U ∧ ∀ z, ‖f q z‖ ≤ C ∧ ‖f' q z‖ ≤ C} ∈ 𝓝 p :=
    Filter.inter_mem (h.isOpen.mem_nhds hp) hC
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => C) hs ?_
    (h.integrable hp) (h.measurable_deriv p hp) ?_ (integrable_const C) ?_
  · filter_upwards [h.isOpen.mem_nhds hp] with q hq using h.measurable q hq
  · exact ae_of_all _ fun z q hq => (hq.2 z).2
  · exact ae_of_all _ fun z q hq => h.hasFDerivAt q hq.1 z

theorem continuousOn_integral_deriv [IsFiniteMeasure lam] (h : SmoothFamily lam U f f') :
    ContinuousOn (fun p => ∫ z, f' p z ∂lam) U := by
  intro p hp
  obtain ⟨C, hC⟩ := h.bounded p hp
  refine (continuousAt_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const C)
    ?_).continuousWithinAt
  · filter_upwards [h.isOpen.mem_nhds hp] with q hq using h.measurable_deriv q hq
  · filter_upwards [hC] with q hq using ae_of_all _ fun z => (hq z).2
  · exact ae_of_all _ fun z => (h.continuousOn z).continuousAt (h.isOpen.mem_nhds hp)

theorem contDiffOn_integral [IsFiniteMeasure lam] (h : SmoothFamily lam U f f') :
    ContDiffOn ℝ 1 (fun p => ∫ z, f p z ∂lam) U := fun _ hp =>
  (contDiffAt_one_iff.2 ⟨fun p => ∫ z, f' p z ∂lam, U, h.isOpen.mem_nhds hp,
    h.continuousOn_integral_deriv, fun _ hq => h.hasFDerivAt_integral hq⟩).contDiffWithinAt

/-- The product of a family of functions of `p` and a family of vectors that depend on `q`. -/
theorem smul_prod {w : E → Z → ℝ} {w' : E → Z → E →L[ℝ] ℝ} {O : Set F} {g : F → Z → W}
    {g' : F → Z → F →L[ℝ] W} (hw : SmoothFamily lam U w w') (hg : SmoothFamily lam O g g') :
    SmoothFamily lam (U ×ˢ O) (fun p z => w p.1 z • g p.2 z) fun p z =>
      w p.1 z • (g' p.2 z ∘L ContinuousLinearMap.snd ℝ E F) +
        (w' p.1 z ∘L ContinuousLinearMap.fst ℝ E F).smulRight (g p.2 z) where
  isOpen := hw.isOpen.prod hg.isOpen
  measurable p hp := (hw.measurable p.1 hp.1).smul (hg.measurable p.2 hp.2)
  measurable_deriv p hp := by
    have h1 : AEStronglyMeasurable
        (fun z => g' p.2 z ∘L ContinuousLinearMap.snd ℝ E F) lam :=
      (continuous_id.clm_comp continuous_const).comp_aestronglyMeasurable
        (hg.measurable_deriv p.2 hp.2)
    have h2 : AEStronglyMeasurable
        (fun z => w' p.1 z ∘L ContinuousLinearMap.fst ℝ E F) lam :=
      (continuous_id.clm_comp continuous_const).comp_aestronglyMeasurable
        (hw.measurable_deriv p.1 hp.1)
    have h3 := (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (E × F) W).continuous₂.comp_aestronglyMeasurable
      (h2.prodMk (hg.measurable p.2 hp.2))
    exact ((hw.measurable p.1 hp.1).smul h1).add h3
  hasFDerivAt p hp z := by
    have h1 : HasFDerivAt (fun p : E × F => w p.1 z)
        (w' p.1 z ∘L ContinuousLinearMap.fst ℝ E F) p :=
      (hw.hasFDerivAt p.1 hp.1 z).comp p hasFDerivAt_fst
    have h2 : HasFDerivAt (fun p : E × F => g p.2 z)
        (g' p.2 z ∘L ContinuousLinearMap.snd ℝ E F) p :=
      (hg.hasFDerivAt p.2 hp.2 z).comp p hasFDerivAt_snd
    exact h1.smul h2
  continuousOn z := by
    have m1 : MapsTo Prod.fst (U ×ˢ O) U := fun p hp => hp.1
    have m2 : MapsTo Prod.snd (U ×ˢ O) O := fun p hp => hp.2
    have h1 : ContinuousOn (fun p : E × F => w p.1 z) (U ×ˢ O) := fun p hp =>
      ((hw.hasFDerivAt p.1 hp.1 z).continuousAt.comp continuousAt_fst).continuousWithinAt
    have h2 : ContinuousOn (fun p : E × F => g p.2 z) (U ×ˢ O) := fun p hp =>
      ((hg.hasFDerivAt p.2 hp.2 z).continuousAt.comp continuousAt_snd).continuousWithinAt
    have h3 : ContinuousOn (fun p : E × F => g' p.2 z ∘L ContinuousLinearMap.snd ℝ E F)
        (U ×ˢ O) :=
      (continuous_id.clm_comp continuous_const).comp_continuousOn
        ((hg.continuousOn z).comp continuousOn_snd m2)
    have h4 : ContinuousOn (fun p : E × F => w' p.1 z ∘L ContinuousLinearMap.fst ℝ E F)
        (U ×ˢ O) :=
      (continuous_id.clm_comp continuous_const).comp_continuousOn
        ((hw.continuousOn z).comp continuousOn_fst m1)
    have h5 := (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (E × F) W).continuous₂.comp_continuousOn
      (h4.prodMk h2)
    exact (h1.smul h3).add h5
  bounded p hp := by
    obtain ⟨C, hC⟩ := hw.bounded p.1 hp.1
    obtain ⟨D, hD⟩ := hg.bounded p.2 hp.2
    refine ⟨|C| * |D| + |C| * |D|, ?_⟩
    have hC' : ∀ᶠ q : E × F in 𝓝 p, ∀ z, ‖w q.1 z‖ ≤ C ∧ ‖w' q.1 z‖ ≤ C :=
      continuousAt_fst.eventually hC
    have hD' : ∀ᶠ q : E × F in 𝓝 p, ∀ z, ‖g q.2 z‖ ≤ D ∧ ‖g' q.2 z‖ ≤ D :=
      continuousAt_snd.eventually hD
    filter_upwards [hC', hD'] with q hq1 hq2 z
    have a1 := (hq1 z).1.trans (le_abs_self C)
    have a2 := (hq1 z).2.trans (le_abs_self C)
    have b1 := (hq2 z).1.trans (le_abs_self D)
    have b2 := (hq2 z).2.trans (le_abs_self D)
    have c1 : ‖g' q.2 z ∘L ContinuousLinearMap.snd ℝ E F‖ ≤ |D| := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      calc ‖g' q.2 z‖ * ‖ContinuousLinearMap.snd ℝ E F‖ ≤ |D| * 1 :=
            mul_le_mul b2 (ContinuousLinearMap.norm_snd_le ..) (norm_nonneg _) (abs_nonneg _)
        _ = |D| := mul_one _
    have c2 : ‖w' q.1 z ∘L ContinuousLinearMap.fst ℝ E F‖ ≤ |C| := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      calc ‖w' q.1 z‖ * ‖ContinuousLinearMap.fst ℝ E F‖ ≤ |C| * 1 :=
            mul_le_mul a2 (ContinuousLinearMap.norm_fst_le ..) (norm_nonneg _) (abs_nonneg _)
        _ = |C| := mul_one _
    have hCD : 0 ≤ |C| * |D| := by positivity
    constructor
    · rw [norm_smul]
      exact (mul_le_mul a1 b1 (norm_nonneg _) (abs_nonneg _)).trans (by linarith)
    · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul]
        exact mul_le_mul a1 c1 (norm_nonneg _) (abs_nonneg _)
      · rw [ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul c2 b1 (norm_nonneg _) (abs_nonneg _)

end SmoothFamily

end General

/-! ### Functions on the boundary times the ball -/

section Ball

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W]

theorem exists_bound {F : Boundary V × V → W} (hF : ContinuousOn F (univ ×ˢ ball 0 1)) {y : V}
    (hy : y ∈ ball (0 : V) 1) : ∃ C : ℝ, ∀ᶠ y' in 𝓝 y, ∀ ξ, ‖F (ξ, y')‖ ≤ C := by
  obtain ⟨r, hr, hr1⟩ := exists_between (mem_ball_zero_iff.1 hy)
  have hK : IsCompact ((univ : Set (Boundary V)) ×ˢ closedBall (0 : V) r) :=
    isCompact_univ.prod (isCompact_closedBall _ _)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hF.mono (prod_mono_right (closedBall_subset_ball hr1)))
  refine ⟨C, ?_⟩
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hr)] with y' hy' ξ
  exact hC _ ⟨mem_univ _, ball_subset_closedBall hy'⟩

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem continuous_left {F : Boundary V × V → W} (hF : ContinuousOn F (univ ×ˢ ball 0 1)) {y : V}
    (hy : y ∈ ball (0 : V) 1) : Continuous fun ξ => F (ξ, y) :=
  hF.comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨mem_univ _, hy⟩

variable [NormedSpace ℝ W] [MeasurableSpace V] [BorelSpace V] {Z : Type*} [MeasurableSpace Z]

/-- A continuously differentiable function on the ball that depends on a boundary point `Ψ z`. -/
theorem smoothFamily_comp {F : Boundary V × V → W} {F' : Boundary V × V → V →L[ℝ] W}
    (hF : ContinuousOn F (univ ×ˢ ball 0 1)) (hF' : ContinuousOn F' (univ ×ˢ ball 0 1))
    (hd : ∀ ξ, ∀ y ∈ ball (0 : V) 1, HasFDerivAt (fun y => F (ξ, y)) (F' (ξ, y)) y)
    (lam : Measure Z) {Ψ : Z → Boundary V} (hΨ : Measurable Ψ) :
    SmoothFamily lam (ball 0 1) (fun y z => F (Ψ z, y)) fun y z => F' (Ψ z, y) where
  isOpen := isOpen_ball
  measurable _ hy :=
    ((continuous_left hF hy).stronglyMeasurable.comp_measurable hΨ).aestronglyMeasurable
  measurable_deriv _ hy :=
    ((continuous_left hF' hy).stronglyMeasurable.comp_measurable hΨ).aestronglyMeasurable
  hasFDerivAt y hy z := hd (Ψ z) y hy
  continuousOn z :=
    hF'.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hy => ⟨mem_univ _, hy⟩
  bounded y hy := by
    obtain ⟨C, hC⟩ := exists_bound hF hy
    obtain ⟨D, hD⟩ := exists_bound hF' hy
    refine ⟨max C D, ?_⟩
    filter_upwards [hC, hD] with y' h1 h2 z
    exact ⟨(h1 _).trans (le_max_left _ _), (h2 _).trans (le_max_right _ _)⟩

namespace Lines

variable (L : Lines V)

theorem smoothFamily_busemann (lam : Measure Z) {Ψ : Z → Boundary V} (hΨ : Measurable Ψ) :
    SmoothFamily lam (ball 0 1) (fun y z => L.busemann (Ψ z) y)
      fun y z => innerSL ℝ (L.grad (Ψ z) y) :=
  smoothFamily_comp (F := fun p => L.busemann p.1 p.2)
    (F' := fun p => innerSL ℝ (L.grad p.1 p.2)) L.continuousOn_busemann
    ((innerSL ℝ).continuous.comp_continuousOn L.continuousOn_grad)
    (fun ξ _ hy => L.hasFDerivAt_busemann ξ hy) lam hΨ

theorem smoothFamily_grad (lam : Measure Z) {Ψ : Z → Boundary V} (hΨ : Measurable Ψ) :
    SmoothFamily lam (ball 0 1) (fun y z => L.grad (Ψ z) y) fun y z => L.hessAt (Ψ z) y :=
  smoothFamily_comp (F := fun p => L.grad p.1 p.2) (F' := fun p => L.hessAt p.1 p.2)
    L.continuousOn_grad L.continuousOn_hessAt (fun ξ _ hy => L.hasFDerivAt_grad ξ hy) lam hΨ

end Lines

end Ball

end QuaternionicCayleyMERigidity.Lib.Taut.Bary
