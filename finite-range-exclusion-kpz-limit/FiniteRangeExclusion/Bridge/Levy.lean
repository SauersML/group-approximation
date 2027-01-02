/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Products of one-variable functions determine convergence in law

If `E ∏ f i (V T i) → E ∏ f i (Z i)` for all Lipschitz `f i` with values in `[0, 2]`, then `V T`
converges in law to `Z` (`tendsto_of_products`).
-/

@[expose] public section

open MeasureTheory Filter Finset Complex
open scoped Topology BoundedContinuousFunction RealInnerProductSpace NNReal

namespace FiniteRangeExclusion.Bridge

variable {ι : Type} [Fintype ι]

/-- A test function of one variable. -/
structure Test (f : ℝ → ℝ) : Prop where
  nonneg : ∀ u, 0 ≤ f u
  le : ∀ u, f u ≤ 2
  lipschitz : ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ u v, |f u - f v| ≤ Λ * |u - v|

theorem Test.continuous {f : ℝ → ℝ} (h : Test f) : Continuous f := by
  obtain ⟨Λ, Λ0, hΛ⟩ := h.lipschitz
  refine (LipschitzWith.of_dist_le_mul (K := Λ.toNNReal) fun u v => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ Λ0]
  exact hΛ u v

theorem test_one : Test fun _ => 1 :=
  ⟨fun _ => zero_le_one, fun _ => one_le_two, 0, le_rfl, fun _ _ => by simp⟩

theorem test_cos (a : ℝ) : Test fun u => 1 + Real.cos (a * u) := by
  refine ⟨fun u => ?_, fun u => ?_, |a|, abs_nonneg _, fun u v => ?_⟩
  · linarith [Real.neg_one_le_cos (a * u)]
  · linarith [Real.cos_le_one (a * u)]
  · rw [add_sub_add_left_eq_sub, ← abs_mul, mul_sub]
    exact Real.abs_cos_sub_cos_le _ _

theorem test_sin (a : ℝ) : Test fun u => 1 + Real.sin (a * u) := by
  refine ⟨fun u => ?_, fun u => ?_, |a|, abs_nonneg _, fun u v => ?_⟩
  · linarith [Real.neg_one_le_sin (a * u)]
  · linarith [Real.sin_le_one (a * u)]
  · rw [add_sub_add_left_eq_sub, ← abs_mul, mul_sub]
    exact Real.abs_sin_sub_sin_le _ _

theorem integrable_prod_test {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : ι → ℝ → ℝ} (hf : ∀ i, Test (f i)) {V : Ω → ι → ℝ} (hV : Measurable V) :
    Integrable (fun ω => ∏ i, f i (V ω i)) μ := by
  have m : Measurable fun ω => ∏ i, f i (V ω i) :=
    Finset.measurable_prod _ fun i _ =>
      (hf i).continuous.measurable.comp ((measurable_pi_apply i).comp hV)
  refine Integrable.of_bound m.aestronglyMeasurable (2 ^ Fintype.card ι)
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (prod_nonneg fun i _ => (hf i).nonneg _), ← card_univ, ← prod_const]
  exact prod_le_prod₀ (fun i _ => (hf i).nonneg _) fun i _ => (hf i).le _

/-- The expansion of a product of `g i - 1`. -/
theorem integral_prod_sub_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [DecidableEq ι] {g : ι → ℝ → ℝ} (hg : ∀ i, Test (g i)) {V : Ω → ι → ℝ} (hV : Measurable V) :
    ∫ ω, ∏ i, (g i (V ω i) - 1) ∂μ = ∑ U ∈ (univ : Finset ι).powerset,
      (-1) ^ (univ \ U).card *
        ∫ ω, ∏ i, (if i ∈ U then g i else fun _ => 1) (V ω i) ∂μ := by
  have ht : ∀ U : Finset ι, ∀ i, Test (if i ∈ U then g i else fun _ => 1) := by
    intro U i
    split
    · exact hg i
    · exact test_one
  have e : ∀ ω, ∏ i, (g i (V ω i) - 1) = ∑ U ∈ (univ : Finset ι).powerset,
      (-1) ^ (univ \ U).card * ∏ i, (if i ∈ U then g i else fun _ => 1) (V ω i) := by
    intro ω
    simp only [sub_eq_add_neg]
    rw [prod_add]
    refine sum_congr rfl fun U _ => ?_
    rw [prod_const, mul_comm]
    congr 1
    have : ∀ i, (if i ∈ U then g i else fun _ => 1) (V ω i) =
        if i ∈ U then g i (V ω i) else 1 := fun i => by split <;> rfl
    simp only [this]
    rw [prod_ite_mem, univ_inter]
  simp only [e]
  rw [integral_finsetSum]
  · exact sum_congr rfl fun U _ => integral_const_mul _ _
  · exact fun U _ => (integrable_prod_test (ht U) hV).const_mul _

theorem cexp_inner [DecidableEq ι] (v : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    cexp ((⟪WithLp.toLp 2 v, x⟫ : ℝ) * I) = ∑ S ∈ (univ : Finset ι).powerset,
      I ^ (univ \ S).card *
        ((∏ i, (if i ∈ S then Real.cos (x i * v i) else Real.sin (x i * v i)) : ℝ) : ℂ) := by
  have e1 : (⟪WithLp.toLp 2 v, x⟫ : ℝ) = ∑ i, x i * v i := by
    rw [PiLp.inner_apply]
    exact sum_congr rfl fun i _ => by simp
  rw [e1]
  push_cast
  rw [sum_mul, Complex.exp_sum]
  simp only [Complex.exp_mul_I]
  rw [prod_add]
  refine sum_congr rfl fun S hS => ?_
  rw [prod_mul_distrib, prod_const]
  have e2 : ∏ i, (((if i ∈ S then Real.cos (x i * v i) else Real.sin (x i * v i)) : ℝ) : ℂ) =
      (∏ i ∈ S, Complex.cos ((x i : ℂ) * (v i : ℂ))) *
        ∏ i ∈ univ \ S, Complex.sin ((x i : ℂ) * (v i : ℂ)) := by
    rw [← prod_sdiff (subset_univ S), mul_comm]
    refine congrArg₂ (· * ·) (prod_congr rfl fun i hi => ?_) (prod_congr rfl fun i hi => ?_)
    · rw [if_pos hi]; push_cast; rfl
    · rw [if_neg (mem_sdiff.1 hi).2]; push_cast; rfl
  rw [e2]
  ring

theorem measurable_toLp' : Measurable fun v : ι → ℝ => (WithLp.toLp 2 v : EuclideanSpace ℝ ι) :=
  (PiLp.continuous_toLp 2 _).measurable

theorem integral_map_toLp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (W : Ω → ι → ℝ)
    (hW : Measurable W) (G : (ι → ℝ) →ᵇ ℝ) :
    ∫ y : EuclideanSpace ℝ ι, G (WithLp.ofLp y) ∂(μ.map fun ω => WithLp.toLp 2 (W ω)) =
      ∫ ω, G (W ω) ∂μ := by
  have hm : Measurable fun ω => (WithLp.toLp 2 (W ω) : EuclideanSpace ℝ ι) :=
    measurable_toLp'.comp hW
  exact integral_map hm.aemeasurable
    (G.continuous.comp (PiLp.continuous_ofLp 2 _)).aestronglyMeasurable

theorem charFun_map_toLp [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (W : Ω → ι → ℝ) (hW : Measurable W) (x : EuclideanSpace ℝ ι) :
    charFun (μ.map fun ω => WithLp.toLp 2 (W ω)) x = ∑ S ∈ (univ : Finset ι).powerset,
      I ^ (univ \ S).card * ((∫ ω, ∏ i,
        (if i ∈ S then Real.cos (x i * W ω i) else Real.sin (x i * W ω i)) ∂μ : ℝ) : ℂ) := by
  have hm : Measurable fun ω => (WithLp.toLp 2 (W ω) : EuclideanSpace ℝ ι) :=
    measurable_toLp'.comp hW
  have hc : Continuous fun y : EuclideanSpace ℝ ι => cexp ((⟪y, x⟫ : ℝ) * I) := by fun_prop
  rw [charFun_apply, integral_map hm.aemeasurable hc.aestronglyMeasurable]
  simp only [cexp_inner]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun S _ => ?_
    rw [integral_const_mul, integral_complex_ofReal]
  · intro S _
    refine (Integrable.ofReal ?_).const_mul _
    have m : Measurable fun ω => ∏ i,
        (if i ∈ S then Real.cos (x i * W ω i) else Real.sin (x i * W ω i)) := by
      refine Finset.measurable_prod _ fun i _ => ?_
      have mi : Measurable fun ω => x i * W ω i :=
        ((measurable_pi_apply i).comp hW).const_mul _
      split
      · exact Real.continuous_cos.measurable.comp mi
      · exact Real.continuous_sin.measurable.comp mi
    refine Integrable.of_bound m.aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    change |∏ i ∈ (univ : Finset ι),
      (if i ∈ S then Real.cos (x i * W ω i) else Real.sin (x i * W ω i))| ≤ 1
    rw [Finset.abs_prod]
    refine prod_le_one₀ (fun i _ => abs_nonneg _) fun i _ => ?_
    split
    · exact Real.abs_cos_le_one _
    · exact Real.abs_sin_le_one _

/-- **Products of functions of one variable determine convergence in law.** -/
theorem tendsto_of_products {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {V : ℝ → Ω → ι → ℝ} {Z : Ω' → ι → ℝ} (hV : ∀ T, Measurable (V T)) (hZ : Measurable Z)
    (H : ∀ f : ι → ℝ → ℝ, (∀ i, Test (f i)) →
      Tendsto (fun T => ∫ ω, ∏ i, f i (V T ω i) ∂μ) atTop (𝓝 (∫ ω, ∏ i, f i (Z ω i) ∂μ')))
    (G : (ι → ℝ) →ᵇ ℝ) :
    Tendsto (fun T => ∫ ω, G (V T ω) ∂μ) atTop (𝓝 (∫ ω, G (Z ω) ∂μ')) := by
  classical
  refine tendsto_of_seq_tendsto fun u hu => ?_
  have hL : Measurable fun v : ι → ℝ => (WithLp.toLp 2 v : EuclideanSpace ℝ ι) :=
    (PiLp.continuous_toLp 2 _).measurable
  set ν : ℕ → ProbabilityMeasure (EuclideanSpace ℝ ι) := fun k =>
    ⟨μ.map (fun ω => WithLp.toLp 2 (V (u k) ω)),
      (Measure.isProbabilityMeasure_map_iff (hL.comp (hV _)).aemeasurable).2 inferInstance⟩ with hν
  set ν₀ : ProbabilityMeasure (EuclideanSpace ℝ ι) :=
    ⟨μ'.map (fun ω => WithLp.toLp 2 (Z ω)),
      (Measure.isProbabilityMeasure_map_iff (hL.comp hZ).aemeasurable).2 inferInstance⟩ with hν₀
  have lim : Tendsto ν atTop (𝓝 ν₀) := by
    refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun x => ?_
    change Tendsto (fun k => charFun (μ.map fun ω => WithLp.toLp 2 (V (u k) ω)) x) atTop
      (𝓝 (charFun (μ'.map fun ω => WithLp.toLp 2 (Z ω)) x))
    rw [charFun_map_toLp μ' Z hZ x]
    simp only [charFun_map_toLp μ _ (hV _) x]
    refine tendsto_finsetSum _ fun S _ => Tendsto.const_mul _ ?_
    refine (Complex.continuous_ofReal.tendsto _).comp ?_
    set g : ι → ℝ → ℝ := fun i w =>
      1 + (if i ∈ S then Real.cos (x i * w) else Real.sin (x i * w)) with hg
    have tg : ∀ i, Test (g i) := by
      intro i
      by_cases h : i ∈ S
      · simpa only [hg, if_pos h] using test_cos (x i)
      · simpa only [hg, if_neg h] using test_sin (x i)
    have e : ∀ (i : ι) (w : ℝ),
        (if i ∈ S then Real.cos (x i * w) else Real.sin (x i * w)) = g i w - 1 := by
      intro i w
      simp only [hg, add_sub_cancel_left]
    simp only [e]
    rw [integral_prod_sub_one tg hZ]
    simp only [integral_prod_sub_one tg (hV _)]
    refine tendsto_finsetSum _ fun U _ => Tendsto.const_mul _ ((H _ fun i => ?_).comp hu)
    split
    · exact tg i
    · exact test_one
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 lim
    (G.compContinuous ⟨fun y : EuclideanSpace ℝ ι => WithLp.ofLp y, PiLp.continuous_ofLp 2 _⟩)
  change Tendsto (fun k => ∫ y, G (WithLp.ofLp y) ∂(μ.map fun ω => WithLp.toLp 2 (V (u k) ω)))
    atTop (𝓝 (∫ y, G (WithLp.ofLp y) ∂(μ'.map fun ω => WithLp.toLp 2 (Z ω)))) at h
  rw [integral_map_toLp μ' Z hZ G] at h
  exact h.congr fun k => integral_map_toLp μ _ (hV _) G

end FiniteRangeExclusion.Bridge
