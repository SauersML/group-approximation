/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Bary.Unique
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

set_option autoImplicit false

/-!
# The barycentre depends smoothly on parameters

After a motion the barycentre at the parameter `p₀` is the centre. There the derivative of the
gradient of the mean of the Busemann functions is `Lines.hess`, which is positive definite
(`hess_pos`). So the implicit function theorem applies (`barSmooth`).
-/

@[expose] public section

open MeasureTheory Metric Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ENNReal

namespace QuaternionicCayleyMERigidity.Lib.Taut.Bary

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem inner_sq_lt_one {ξ : Boundary V} {v : V} (hv : ‖v‖ = 1) (h1 : (ξ : V) ≠ v)
    (h2 : (ξ : V) ≠ -v) : ⟪(ξ : V), v⟫ ^ 2 < 1 := by
  have hle := abs_real_inner_le_norm (ξ : V) v
  rw [norm_bd, hv, mul_one] at hle
  have a1 : ⟪(ξ : V), v⟫ ≠ 1 := fun h => h1 ((inner_eq_one_iff_of_norm_eq_one (norm_bd ξ) hv).1 h)
  have hv' : ‖-v‖ = 1 := by rw [norm_neg, hv]
  have a2 : ⟪(ξ : V), v⟫ ≠ -1 := fun h => by
    have h3 : ⟪(ξ : V), -v⟫ = 1 := by rw [inner_neg_right, h, neg_neg]
    exact h2 ((inner_eq_one_iff_of_norm_eq_one (norm_bd ξ) hv').1 h3)
  have b1 := lt_of_le_of_ne (abs_le.1 hle).2 a1
  have b2 := lt_of_le_of_ne (abs_le.1 hle).1 (Ne.symm a2)
  nlinarith

variable [MeasurableSpace V] [BorelSpace V]

/-! ### Measures with densities -/

section Weighted

variable {Z : Type*} [MeasurableSpace Z] {lam : Measure Z}

omit [InnerProductSpace ℝ V] [BorelSpace V] in
theorem integral_weighted {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Ψ : Z → Boundary V} (hΨ : Measurable Ψ) {f : Z → ℝ} (hf : AEStronglyMeasurable f lam)
    (h0 : ∀ z, 0 ≤ f z) {F : Boundary V → W}
    (hF : AEStronglyMeasurable F (weighted lam Ψ f)) :
    ∫ ξ, F ξ ∂(weighted lam Ψ f) = ∫ z, f z • F (Ψ z) ∂lam := by
  rw [weighted] at hF ⊢
  rw [integral_map hΨ.aemeasurable hF, integral_withDensity_eq_integral_toReal_smul₀
    hf.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun z => by simp only [ENNReal.toReal_ofReal (h0 z)])

omit [InnerProductSpace ℝ V] [BorelSpace V] in
theorem isFiniteMeasure_weighted {Ψ : Z → Boundary V} {f : Z → ℝ} (hf : Integrable f lam) :
    IsFiniteMeasure (weighted lam Ψ f) := by
  haveI := isFiniteMeasure_withDensity_ofReal hf.hasFiniteIntegral
  unfold weighted
  infer_instance

omit [InnerProductSpace ℝ V] in
theorem weighted_map {Ψ : Z → Boundary V} (hΨ : Measurable Ψ) (f : Z → ℝ)
    (e : Boundary V ≃ₜ Boundary V) :
    (weighted lam Ψ f).map e = weighted lam (e ∘ Ψ) f := by
  rw [weighted, weighted, Measure.map_map e.measurable hΨ]

end Weighted

namespace Lines

variable [FiniteDimensional ℝ V]

/-! ### The mean of the Hessians -/

theorem integrable_hessAt (L : Lines V) (μ : Measure (Boundary V)) [IsFiniteMeasure μ] :
    Integrable (fun ξ => L.hessAt ξ 0) μ :=
  (L.smoothFamily_grad μ measurable_id).integrable_deriv zero_mem_ball

omit [BorelSpace V] [FiniteDimensional ℝ V] in
theorem hess_eq (L : Lines V) (μ : Measure (Boundary V)) :
    L.hess μ = ∫ ξ, L.hessAt ξ 0 ∂μ := by
  simp only [hess, hessAt_zero]

theorem hess_apply (L : Lines V) (μ : Measure (Boundary V)) [IsFiniteMeasure μ] (v : V) :
    L.hess μ v = ∫ ξ, L.hessAt ξ 0 v ∂μ := by
  rw [hess_eq, ContinuousLinearMap.integral_apply (L.integrable_hessAt μ)]

theorem inner_hess (L : Lines V) (μ : Measure (Boundary V)) [IsFiniteMeasure μ] (v u : V) :
    ⟪L.hess μ v, u⟫ =
      ∫ ξ : Boundary V, (⟪v, u⟫ - 2 * (⟪(ξ : V), v⟫ * ⟪(ξ : V), u⟫) + ⟪L.proj ξ v, u⟫) ∂μ := by
  rw [hess_apply, real_inner_comm,
    ← integral_inner ((L.integrable_hessAt μ).apply_continuousLinearMap v)]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [hessAt_zero, sub_apply, add_apply,
    smul_apply, ContinuousLinearMap.id_apply, rankOne_apply]
  rw [real_inner_comm, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left]

theorem hess_pos (L : Lines V) {μ : Measure (Boundary V)} [IsFiniteMeasure μ] (hμ : SmallAtoms μ)
    {v : V} (hv0 : v ≠ 0) : 0 < ⟪L.hess μ v, v⟫ := by
  have hunit : ∀ {v : V}, ‖v‖ = 1 → 0 < ⟪L.hess μ v, v⟫ := by
    intro v hv
    have hv' : ‖-v‖ = 1 := by rw [norm_neg, hv]
    have hint : Integrable (fun ξ : Boundary V =>
        ⟪v, v⟫ - 2 * (⟪(ξ : V), v⟫ * ⟪(ξ : V), v⟫) + ⟪L.proj ξ v, v⟫) μ := by
      have h1 : Integrable (fun ξ : Boundary V => ⟪L.hessAt ξ 0 v, v⟫) μ :=
        ((L.integrable_hessAt μ).apply_continuousLinearMap v).inner_const v
      refine h1.congr (ae_of_all _ fun ξ => ?_)
      simp only [hessAt_zero, sub_apply, add_apply,
        smul_apply, ContinuousLinearMap.id_apply, rankOne_apply]
      rw [inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    rw [inner_hess]
    refine integral_pos_of_two hμ ⟨v, mem_sphere_zero_iff_norm.2 hv⟩
      ⟨-v, mem_sphere_zero_iff_norm.2 hv'⟩ hint (fun ξ => ?_) fun ξ ha hb => ?_
    · have h1 := abs_real_inner_le_norm (ξ : V) v
      rw [norm_bd, hv, mul_one] at h1
      have h2 : ⟪(ξ : V), v⟫ ^ 2 ≤ 1 := by
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) h1
      have h3 := L.inner_sq_le_norm_proj_sq ξ v
      rw [L.inner_proj_self, real_inner_self_eq_norm_sq, hv]
      nlinarith
    · have h2 := inner_sq_lt_one (ξ := ξ) hv (fun h => ha (Subtype.ext h))
        fun h => hb (Subtype.ext h)
      have h3 := L.inner_sq_le_norm_proj_sq ξ v
      rw [L.inner_proj_self, real_inner_self_eq_norm_sq, hv]
      nlinarith
  have hn := norm_pos_iff.2 hv0
  have h1 : ‖‖v‖⁻¹ • v‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have h2 := hunit h1
  rw [map_smul, real_inner_smul_left, real_inner_smul_right] at h2
  have hi : 0 < ‖v‖⁻¹ := inv_pos.2 hn
  exact pos_of_mul_pos_right (pos_of_mul_pos_right h2 hi.le) hi.le

theorem hess_isInvertible (L : Lines V) {μ : Measure (Boundary V)} [IsFiniteMeasure μ]
    (hμ : SmallAtoms μ) : (L.hess μ).IsInvertible := by
  have hinj : Function.Injective (L.hess μ : V →ₗ[ℝ] V) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra h0
    have h := L.hess_pos hμ h0
    have hv' : L.hess μ v = 0 := hv
    rw [hv', inner_zero_left] at h
    exact lt_irrefl _ h
  exact ⟨(LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv, by ext v; rfl⟩

/-! ### The implicit function theorem -/

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Z]

theorem barSmooth_at [CompleteSpace E] {L : Lines V} (hL : L.Homogeneous) {lam : Measure Z}
    [IsFiniteMeasure lam] {Ψ : Z → Boundary V} (hΨ : Measurable Ψ) {U : Set E} {w : E → Z → ℝ}
    {w' : E → Z → E →L[ℝ] ℝ} (hw : SmoothFamily lam U w w') (h0 : ∀ p ∈ U, ∀ z, 0 ≤ w p z)
    (hs : ∀ p ∈ U, SmallAtoms (weighted lam Ψ (w p))) {p₀ : E} (hp₀ : p₀ ∈ U) (g : L.Motion)
    (hg : g.toFun (L.bar (weighted lam Ψ (w p₀))) = 0) :
    ∃ φ : E → V, ContDiffAt ℝ 1 φ p₀ ∧ φ p₀ = 0 ∧
      (∀ᶠ p in 𝓝 p₀, g.toFun (L.bar (weighted lam Ψ (w p))) = φ p) ∧
      ∀ (e : E) (u : V), ⟪L.hess ((weighted lam Ψ (w p₀)).map g.bd) (fderiv ℝ φ p₀ e), u⟫ =
        ∫ z, w' p₀ z e * ⟪(g.bd (Ψ z) : V), u⟫ ∂lam := by
  have hΨ' : Measurable (g.bd ∘ Ψ) := g.bd.measurable.comp hΨ
  have hfin : ∀ p ∈ U, IsFiniteMeasure (weighted lam Ψ (w p)) := fun p hp =>
    isFiniteMeasure_weighted (hw.integrable hp)
  have hfin' : ∀ p ∈ U, IsFiniteMeasure (weighted lam (g.bd ∘ Ψ) (w p)) := fun p hp =>
    isFiniteMeasure_weighted (hw.integrable hp)
  have hs' : ∀ p ∈ U, SmallAtoms (weighted lam (g.bd ∘ Ψ) (w p)) := fun p hp => by
    rw [← weighted_map hΨ]
    exact (hs p hp).map g.bd
  have hbar : ∀ p ∈ U, L.bar (weighted lam (g.bd ∘ Ψ) (w p)) =
      g.toFun (L.bar (weighted lam Ψ (w p))) := fun p hp => by
    rw [← weighted_map hΨ]
    exact barEquivariant hL _ (hfin p hp) (hs p hp) g
  -- the gradient of the mean, as a function of the parameter and the point
  have hF := hw.smul_prod (L.smoothFamily_grad lam hΨ')
  set G : E × V → V := fun p => ∫ z, w p.1 z • L.grad ((g.bd ∘ Ψ) z) p.2 ∂lam with hG
  have hGm : ∀ p ∈ U, ∀ y ∈ ball (0 : V) 1,
      G (p, y) = L.meanGrad (weighted lam (g.bd ∘ Ψ) (w p)) y := fun p hp y hy =>
    (integral_weighted hΨ' (hw.measurable p hp) (h0 p hp)
      (continuous_left L.continuousOn_grad hy).aestronglyMeasurable).symm
  have hmem : ((p₀, 0) : E × V) ∈ U ×ˢ ball (0 : V) 1 := ⟨hp₀, zero_mem_ball⟩
  have hcd : ContDiffAt ℝ 1 G (p₀, 0) :=
    hF.contDiffOn_integral.contDiffAt (hF.isOpen.mem_nhds hmem)
  have hd := hF.hasFDerivAt_integral hmem
  have hdint := hF.integrable_deriv hmem
  have hG0 : G (p₀, 0) = 0 := by
    haveI := hfin' p₀ hp₀
    rw [hGm p₀ hp₀ 0 zero_mem_ball]
    have h := L.isBar_bar (hs' p₀ hp₀)
    rw [hbar p₀ hp₀, hg] at h
    exact h.meanGrad_eq_zero
  -- its two partial derivatives at the centre
  have hd2 : ∀ y : V, fderiv ℝ G (p₀, 0) (0, y) =
      L.hess (weighted lam (g.bd ∘ Ψ) (w p₀)) y := by
    intro y
    haveI := hfin' p₀ hp₀
    have hc : Continuous fun ξ => L.hessAt ξ 0 y :=
      (continuous_left L.continuousOn_hessAt zero_mem_ball).clm_apply continuous_const
    rw [hd.fderiv, ContinuousLinearMap.integral_apply hdint, hess_apply,
      integral_weighted hΨ' (hw.measurable p₀ hp₀) (h0 p₀ hp₀) hc.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp
  have hd1 : ∀ e : E, fderiv ℝ G (p₀, 0) (e, 0) =
      -∫ z, w' p₀ z e • (g.bd (Ψ z) : V) ∂lam := by
    intro e
    rw [hd.fderiv, ContinuousLinearMap.integral_apply hdint, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp [grad_zero]
  have hinv : (fderiv ℝ G (p₀, 0) ∘L .inr ℝ E V).IsInvertible := by
    haveI := hfin' p₀ hp₀
    have h : fderiv ℝ G (p₀, 0) ∘L .inr ℝ E V = L.hess (weighted lam (g.bd ∘ Ψ) (w p₀)) := by
      ext y
      exact hd2 y
    rw [h]
    exact L.hess_isInvertible (hs' p₀ hp₀)
  set φ : E → V := hcd.implicitFunction one_ne_zero hinv with hφ
  have hφ1 : ContDiffAt ℝ 1 φ p₀ := hcd.contDiffAt_implicitFunction one_ne_zero hinv
  have hφ0 : φ p₀ = 0 := hcd.implicitFunction_apply_self one_ne_zero hinv
  have hφG : ∀ᶠ p in 𝓝 p₀, G (p, φ p) = 0 := by
    have h := hcd.eventually_apply_implicitFunction one_ne_zero hinv
    rw [hG0] at h
    exact h
  have hφb : ∀ᶠ p in 𝓝 p₀, φ p ∈ ball (0 : V) 1 := by
    refine hφ1.continuousAt.eventually_mem ?_
    rw [hφ0]
    exact ball_mem_nhds _ one_pos
  refine ⟨φ, hφ1, hφ0, ?_, fun e u => ?_⟩
  · filter_upwards [hφG, hφb, hw.isOpen.mem_nhds hp₀] with p h1 h2 hp
    haveI := hfin' p hp
    rw [← hbar p hp]
    refine bar_eq hL (hs' p hp) (isBar_of_meanGrad hL (hs' p hp) h2 ?_)
    rw [← hGm p hp _ h2]
    exact h1
  · have hφd : HasFDerivAt φ (fderiv ℝ φ p₀) p₀ :=
      (hφ1.differentiableAt one_ne_zero).hasFDerivAt
    have hGd : HasFDerivAt G (fderiv ℝ G (p₀, 0)) (p₀, φ p₀) := by
      rw [hφ0]
      exact (hcd.differentiableAt one_ne_zero).hasFDerivAt
    have hc : HasFDerivAt (fun p => G (p, φ p))
        (fderiv ℝ G (p₀, 0) ∘L (ContinuousLinearMap.id ℝ E).prod (fderiv ℝ φ p₀)) p₀ :=
      HasFDerivAt.comp (f := fun p => (p, φ p)) p₀ hGd ((hasFDerivAt_id p₀).prodMk hφd)
    have hz : HasFDerivAt (fun p => G (p, φ p)) (0 : E →L[ℝ] V) p₀ :=
      (hasFDerivAt_const (0 : V) p₀).congr_of_eventuallyEq hφG
    have h1 := congrArg (fun A : E →L[ℝ] V => A e) (hc.unique hz)
    have h2 : fderiv ℝ G (p₀, 0) (e, fderiv ℝ φ p₀ e) = 0 := h1
    have h3 : ((e, fderiv ℝ φ p₀ e) : E × V) = (e, 0) + (0, fderiv ℝ φ p₀ e) := by simp
    rw [h3, map_add, hd1, hd2, ← weighted_map hΨ, neg_add_eq_zero] at h2
    have hint : Integrable (fun z => w' p₀ z e • (g.bd (Ψ z) : V)) lam := by
      have h := (hdint.apply_continuousLinearMap ((e, 0) : E × V)).neg
      refine h.congr (ae_of_all _ fun z => ?_)
      simp [grad_zero]
    rw [← h2, real_inner_comm, ← integral_inner hint]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [real_inner_smul_right]
    rw [real_inner_comm]

theorem barSmooth [CompleteSpace E] {L : Lines V} (hL : L.Homogeneous) : L.BarSmooth E Z := by
  intro lam Ψ U w w' hlam hΨ hw h0 hs
  have hfin : ∀ p ∈ U, IsFiniteMeasure (weighted lam Ψ (w p)) := fun p hp =>
    isFiniteMeasure_weighted (hw.integrable hp)
  refine ⟨fun p hp => ?_, fun p hp g hg e u => ?_⟩
  · haveI := hfin p hp
    obtain ⟨g, hg⟩ := hL _ (L.bar_mem (hs p hp))
    obtain ⟨φ, hφ, hφ0, hev, -⟩ := barSmooth_at hL hΨ hw h0 hs hp g hg
    have hgi : ContDiffAt ℝ 1 g.invFun (φ p) := by
      rw [hφ0]
      exact g.smooth_inv.contDiffAt (ball_mem_nhds _ one_pos)
    refine ((hgi.comp p hφ).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hev, hw.isOpen.mem_nhds hp] with q hq hqU
    haveI := hfin q hqU
    rw [Function.comp_apply, ← hq]
    exact (g.left_inv (L.bar_mem (hs q hqU))).symm
  · obtain ⟨φ, hφ, hφ0, hev, hform⟩ := barSmooth_at hL hΨ hw h0 hs hp g hg
    have h : fderiv ℝ (fun p => g.toFun (L.bar (weighted lam Ψ (w p)))) p = fderiv ℝ φ p :=
      Filter.EventuallyEq.fderiv_eq hev
    rw [h]
    exact hform e u

end Lines

end QuaternionicCayleyMERigidity.Lib.Taut.Bary
