/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Metrizable.Urysohn

/-!
# Limits of measurable families of probability measures

Let `κ 0, κ 1, ...` be Markov kernels from a probability space `(Y, η)` to a compact metrizable
space `Z`.  Along an ultrafilter they converge to a Markov kernel `P` in the weak sense

`∫ f(y) (∫ c dκ n y) dη(y) → ∫ f(y) (∫ c dP y) dη(y)`, for `f` integrable and `c` continuous

(`exists_limit_kernel`).  This is the compactness that the definition of an amenable action uses.
It follows from the theorem of Prokhorov for the measures on `Y × Z`.  If the kernels are
equivariant in the limit under a map of `Y` and a map of `Z`, then `P` is equivariant almost
everywhere (`ae_map_eq_of_limit`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal Topology

namespace HyperbolicLatticeCouplings.Lib.Taut.Ergodic

variable {Y Z : Type*} [MeasurableSpace Y] [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
  [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]

section Basics

theorem integrable_continuousMap (α : Measure Z) [IsFiniteMeasure α] (c : C(Z, ℝ)) :
    Integrable (fun z ↦ c z) α :=
  Integrable.of_bound c.continuous.aestronglyMeasurable ‖c‖
    (Eventually.of_forall fun z ↦ c.norm_coe_le_norm z)

theorem norm_integral_continuousMap_le (α : Measure Z) [IsProbabilityMeasure α] (c : C(Z, ℝ)) :
    ‖∫ z, c z ∂α‖ ≤ ‖c‖ := by
  have h := norm_integral_le_of_norm_le_const (μ := α) (f := fun z ↦ c z) (C := ‖c‖)
    (Eventually.of_forall fun z ↦ c.norm_coe_le_norm z)
  rwa [probReal_univ, mul_one] at h

theorem continuous_integral_continuousMap (α : Measure Z) [IsProbabilityMeasure α] :
    Continuous fun c : C(Z, ℝ) ↦ ∫ z, c z ∂α := by
  have h : LipschitzWith 1 fun c : C(Z, ℝ) ↦ ∫ z, c z ∂α := by
    refine LipschitzWith.of_dist_le_mul fun c c' ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
      ← integral_sub (integrable_continuousMap α c) (integrable_continuousMap α c')]
    exact norm_integral_continuousMap_le α (c - c')
  exact h.continuous

/-- Two probability measures are equal if the integrals of a dense sequence of functions agree. -/
theorem eq_of_integral_denseSeq {α β : Measure Z} [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (h : ∀ n, ∫ z, TopologicalSpace.denseSeq C(Z, ℝ) n z ∂α =
      ∫ z, TopologicalSpace.denseSeq C(Z, ℝ) n z ∂β) : α = β := by
  have h1 : ∀ c : C(Z, ℝ), ∫ z, c z ∂α = ∫ z, c z ∂β := fun c ↦
    (TopologicalSpace.denseRange_denseSeq C(Z, ℝ)).induction_on
      (p := fun c ↦ ∫ z, c z ∂α = ∫ z, c z ∂β) c
      (isClosed_eq (continuous_integral_continuousMap α) (continuous_integral_continuousMap β)) h
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ h1 f.toContinuousMap

theorem stronglyMeasurable_integral (κ : Kernel Y Z) [IsMarkovKernel κ] (c : C(Z, ℝ)) :
    StronglyMeasurable fun y ↦ ∫ z, c z ∂κ y :=
  c.continuous.stronglyMeasurable.integral_kernel

theorem integrable_mul_integral {η : Measure Y} {f : Y → ℝ} (hf : Integrable f η)
    (κ : Kernel Y Z) [IsMarkovKernel κ] (c : C(Z, ℝ)) :
    Integrable (fun y ↦ f y * ∫ z, c z ∂κ y) η :=
  hf.mul_bdd (stronglyMeasurable_integral κ c).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ norm_integral_continuousMap_le (κ y) c)

/-- The pairing depends on `f` in a way that is uniform in the kernel. -/
theorem abs_pairing_sub_le {η : Measure Y} {f g : Y → ℝ} (hf : Integrable f η)
    (hg : Integrable g η) (κ : Kernel Y Z) [IsMarkovKernel κ] (c : C(Z, ℝ)) :
    |(∫ y, f y * ∫ z, c z ∂κ y ∂η) - ∫ y, g y * ∫ z, c z ∂κ y ∂η| ≤
      (∫ y, ‖f y - g y‖ ∂η) * ‖c‖ := by
  rw [← integral_sub (integrable_mul_integral hf κ c) (integrable_mul_integral hg κ c),
    ← integral_mul_const, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono ((integrable_mul_integral hf κ c).sub (integrable_mul_integral hg κ c)).norm
      ((hf.sub hg).norm.mul_const _) fun y ↦ ?_)
  change ‖f y * _ - g y * _‖ ≤ ‖f y - g y‖ * ‖c‖
  rw [← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_integral_continuousMap_le (κ y) c) (norm_nonneg _)

end Basics

/-- **Compactness.**  A sequence of Markov kernels has a limit along an ultrafilter. -/
theorem exists_limit_kernel [StandardBorelSpace Y] [Nonempty Z] (η : Measure Y)
    [IsProbabilityMeasure η] (κ : ℕ → Kernel Y Z) [∀ n, IsMarkovKernel (κ n)] :
    ∃ P : Kernel Y Z, IsMarkovKernel P ∧
      ∀ f : Y → ℝ, Integrable f η → ∀ c : C(Z, ℝ),
        Tendsto (fun n ↦ ∫ y, f y * ∫ z, c z ∂κ n y ∂η) (hyperfilter ℕ)
          (𝓝 (∫ y, f y * ∫ z, c z ∂P y ∂η)) := by
  letI := upgradeStandardBorel Y
  letI : MetricSpace Z := TopologicalSpace.metrizableSpaceMetric Z
  let ρ : ℕ → ProbabilityMeasure (Y × Z) := fun n ↦ ⟨η ⊗ₘ κ n, inferInstance⟩
  -- the measures on the product form a tight set, since their first marginals are all `η`
  have htight : IsTightMeasureSet
      {((ν : ProbabilityMeasure (Y × Z)) : Measure (Y × Z)) | ν ∈ range ρ} := by
    refine IsTightMeasureSet.prodMk ?_ IsTightMeasureSet.of_compactSpace
    refine (isTightMeasureSet_singleton (μ := η)).subset ?_
    rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
    exact Measure.fst_compProd η (κ n)
  have hcomp := isCompact_closure_of_isTightMeasureSet htight
  obtain ⟨R, -, hR⟩ := isCompact_iff_ultrafilter_le_nhds.1 hcomp
    (Ultrafilter.map ρ (hyperfilter ℕ)) (le_principal_iff.2 (by
      rw [Ultrafilter.coe_map]
      exact mem_map.2 (Eventually.of_forall fun n ↦ subset_closure (mem_range_self n))))
  have hR' : Tendsto ρ (hyperfilter ℕ) (𝓝 R) := by
    rw [Ultrafilter.coe_map] at hR
    exact hR
  have hlim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hR'
  -- the first marginal of the limit is `η`
  have hfst : (R : Measure (Y × Z)).fst = η := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ ?_
    have h1 : ∀ ν : Measure (Y × Z), ∫ x, g x.1 ∂ν = ∫ y, g y ∂ν.fst := fun ν ↦
      (integral_map measurable_fst.aemeasurable g.continuous.aestronglyMeasurable).symm
    have h2 := hlim (g.compContinuous ⟨Prod.fst, continuous_fst⟩)
    have h3 : ∀ n, ∫ x, g.compContinuous ⟨Prod.fst, continuous_fst⟩ x
        ∂(ρ n : Measure (Y × Z)) = ∫ y, g y ∂η := fun n ↦ by
      have h4 : ((ρ n : ProbabilityMeasure (Y × Z)) : Measure (Y × Z)).fst = η :=
        Measure.fst_compProd η (κ n)
      exact (h1 _).trans (by rw [h4])
    rw [← h1]
    exact tendsto_nhds_unique h2 (tendsto_const_nhds.congr fun n ↦ (h3 n).symm)
  let P : Kernel Y Z := (R : Measure (Y × Z)).condKernel
  have hPm : IsMarkovKernel P := by
    change IsMarkovKernel (R : Measure (Y × Z)).condKernel
    infer_instance
  have hRP : η ⊗ₘ P = (R : Measure (Y × Z)) := by
    have h := (R : Measure (Y × Z)).disintegrate (R : Measure (Y × Z)).condKernel
    rwa [hfst] at h
  -- convergence for bounded continuous functions
  have hcont : ∀ (g : Y →ᵇ ℝ) (c : C(Z, ℝ)),
      Tendsto (fun n ↦ ∫ y, g y * ∫ z, c z ∂κ n y ∂η) (hyperfilter ℕ)
        (𝓝 (∫ y, g y * ∫ z, c z ∂P y ∂η)) := by
    intro g c
    let F : (Y × Z) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x ↦ g x.1 * c x.2)
      ((g.continuous.comp continuous_fst).mul (c.continuous.comp continuous_snd)) (‖g‖ * ‖c‖)
      fun x ↦ by
        rw [norm_mul]
        exact mul_le_mul (g.norm_coe_le_norm _) (c.norm_coe_le_norm _) (norm_nonneg _)
          (norm_nonneg _)
    have hF : ∀ (τ : Kernel Y Z) [IsMarkovKernel τ],
        ∫ x, F x ∂(η ⊗ₘ τ) = ∫ y, g y * ∫ z, c z ∂τ y ∂η := fun τ _ ↦ by
      rw [Measure.integral_compProd (F.integrable _)]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      exact integral_const_mul (g y) fun z ↦ c z
    have h := hlim F
    rw [← hRP, hF P] at h
    exact h.congr fun n ↦ hF (κ n)
  refine ⟨P, hPm, fun f hf c ↦ ?_⟩
  -- and for integrable functions by approximation
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hC : 0 < 3 * (‖c‖ + 1) := by positivity
  obtain ⟨g, hg, hgi⟩ := hf.exists_boundedContinuous_integral_sub_le (div_pos hε hC)
  have hclose : ∀ (τ : Kernel Y Z) [IsMarkovKernel τ],
      |(∫ y, f y * ∫ z, c z ∂τ y ∂η) - ∫ y, g y * ∫ z, c z ∂τ y ∂η| ≤ ε / 3 := fun τ _ ↦ by
    refine (abs_pairing_sub_le hf hgi τ c).trans ?_
    calc (∫ y, ‖f y - g y‖ ∂η) * ‖c‖ ≤ ε / (3 * (‖c‖ + 1)) * (‖c‖ + 1) :=
          mul_le_mul hg (by linarith) (norm_nonneg _) (div_pos hε hC).le
      _ = ε / 3 := by
          field_simp
  filter_upwards [Metric.tendsto_nhds.1 (hcont g c) (ε / 3) (by positivity)] with n hn
  rw [Real.dist_eq] at hn ⊢
  have h1 := abs_le.1 (hclose (κ n))
  have h2 := abs_le.1 (hclose P)
  have h3 := abs_lt.1 hn
  exact abs_lt.2 ⟨by linarith [h1.1, h2.2, h3.1], by linarith [h1.2, h2.1, h3.2]⟩

/-- **Equivariance of the limit.**  `S` is an invertible map of `Y` that preserves null sets and `h`
a continuous map of `Z`.  If `κ n (S y)` and the image of `κ n y` under `h` come together as
`n → ∞`, for almost every `y`, then `P (S y)` is the image of `P y` under `h`, for almost every
`y`. -/
theorem ae_map_eq_of_limit {η : Measure Y} [IsProbabilityMeasure η] {κ : ℕ → Kernel Y Z}
    [∀ n, IsMarkovKernel (κ n)] {P : Kernel Y Z} [IsMarkovKernel P]
    (hP : ∀ f : Y → ℝ, Integrable f η → ∀ c : C(Z, ℝ),
      Tendsto (fun n ↦ ∫ y, f y * ∫ z, c z ∂κ n y ∂η) (hyperfilter ℕ)
        (𝓝 (∫ y, f y * ∫ z, c z ∂P y ∂η)))
    (S : Y ≃ᵐ Y) (hS : Measure.map S η ≪ η) {h : Z → Z} (hh : Continuous h)
    (hκ : ∀ c : C(Z, ℝ), ∀ᵐ y ∂η,
      Tendsto (fun n ↦ (∫ z, c z ∂κ n (S y)) - ∫ z, c (h z) ∂κ n y) atTop (𝓝 0)) :
    ∀ᵐ y ∂η, P (S y) = (P y).map h := by
  -- integrals over `S y` are integrals over `y` with another density
  have hchange : ∀ f : Y → ℝ, Integrable f η → ∃ f' : Y → ℝ, Integrable f' η ∧
      ∀ G : Y → ℝ, ∫ y, f' y * G y ∂η = ∫ y, f y * G (S y) ∂η := by
    intro f hf
    refine ⟨fun y ↦ ((Measure.map S η).rnDeriv η y).toReal * f (S.symm y), ?_, fun G ↦ ?_⟩
    · have h1 : Integrable (fun y ↦ f (S.symm y)) (Measure.map S η) := by
        rw [integrable_map_equiv]
        refine hf.congr (Eventually.of_forall fun y ↦ ?_)
        simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply]
      exact (integrable_rnDeriv_smul_iff hS).2 h1
    · have h2 := integral_rnDeriv_smul hS (f := fun y ↦ f (S.symm y) * G y)
      rw [integral_map_equiv] at h2
      simp only [MeasurableEquiv.symm_apply_apply, smul_eq_mul, ← mul_assoc] at h2
      exact h2
  -- first the integrals of one function
  have hone : ∀ c : C(Z, ℝ), ∀ᵐ y ∂η, ∫ z, c z ∂P (S y) = ∫ z, c (h z) ∂P y := by
    intro c
    let c' : C(Z, ℝ) := c.comp ⟨h, hh⟩
    let D : Y → ℝ := fun y ↦ (∫ z, c z ∂P (S y)) - ∫ z, c' z ∂P y
    have hSm : ∀ τ : Kernel Y Z, IsMarkovKernel τ →
        StronglyMeasurable fun y ↦ ∫ z, c z ∂τ (S y) := fun τ _ ↦
      (stronglyMeasurable_integral τ c).comp_measurable S.measurable
    have hDm : StronglyMeasurable D := (hSm P inferInstance).sub (stronglyMeasurable_integral P c')
    have hDb : ∀ y, ‖D y‖ ≤ ‖c‖ + ‖c'‖ := fun y ↦ (norm_sub_le _ _).trans
      (add_le_add (norm_integral_continuousMap_le _ c) (norm_integral_continuousMap_le _ c'))
    have hD : Integrable D η :=
      Integrable.of_bound hDm.aestronglyMeasurable _ (Eventually.of_forall hDb)
    obtain ⟨D', hD', hD'eq⟩ := hchange D hD
    have h1 := hP D' hD' c
    rw [hD'eq fun y ↦ ∫ z, c z ∂P y] at h1
    have h2 := hP D hD c'
    have h3 : Tendsto (fun n ↦ ∫ y, D y * ((∫ z, c z ∂κ n (S y)) - ∫ z, c' z ∂κ n y) ∂η)
        atTop (𝓝 0) := by
      have h4 : (0 : ℝ) = ∫ _ : Y, 0 ∂η := by simp
      rw [h4]
      refine tendsto_integral_of_dominated_convergence
        (fun _ ↦ (‖c‖ + ‖c'‖) * (‖c‖ + ‖c'‖)) (fun n ↦ ?_) (integrable_const _) (fun n ↦ ?_) ?_
      · exact (hDm.mul ((hSm (κ n) inferInstance).sub
          (stronglyMeasurable_integral (κ n) c'))).aestronglyMeasurable
      · refine Eventually.of_forall fun y ↦ ?_
        rw [norm_mul]
        exact mul_le_mul (hDb y) ((norm_sub_le _ _).trans (add_le_add
          (norm_integral_continuousMap_le _ c) (norm_integral_continuousMap_le _ c')))
          (norm_nonneg _) (by positivity)
      · filter_upwards [hκ c] with y hy
        have h5 := hy.const_mul (D y)
        rw [mul_zero] at h5
        exact h5
    have h6 : ∀ τ : Kernel Y Z, IsMarkovKernel τ →
        ∫ y, D y * ((∫ z, c z ∂τ (S y)) - ∫ z, c' z ∂τ y) ∂η =
          (∫ y, D y * ∫ z, c z ∂τ (S y) ∂η) - ∫ y, D y * ∫ z, c' z ∂τ y ∂η := fun τ hτ ↦ by
      rw [← integral_sub (hD.mul_bdd (hSm τ hτ).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ norm_integral_continuousMap_le _ c))
        (integrable_mul_integral hD τ c')]
      simp only [mul_sub]
    have h7 := (h1.sub h2).congr fun n ↦ by
      rw [hD'eq fun y ↦ ∫ z, c z ∂κ n y, ← h6 (κ n) inferInstance]
    have h8 := tendsto_nhds_unique h7 (h3.mono_left Nat.hyperfilter_le_atTop)
    rw [← h6 P inferInstance] at h8
    have h9 : (fun y ↦ D y * D y) =ᵐ[η] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun y ↦ mul_self_nonneg (D y))
        (hD.mul_bdd hDm.aestronglyMeasurable (Eventually.of_forall hDb))).1 h8
    filter_upwards [h9] with y hy
    exact sub_eq_zero.1 (mul_self_eq_zero.1 hy)
  -- then a dense sequence of functions
  filter_upwards [ae_all_iff.2 fun n ↦ hone (TopologicalSpace.denseSeq C(Z, ℝ) n)] with y hy
  have : IsProbabilityMeasure ((P y).map h) :=
    Measure.isProbabilityMeasure_map hh.measurable.aemeasurable
  refine eq_of_integral_denseSeq fun n ↦ ?_
  rw [hy n, integral_map hh.measurable.aemeasurable
    (ContinuousMap.continuous _).aestronglyMeasurable]

end HyperbolicLatticeCouplings.Lib.Taut.Ergodic
