/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.ProductMeasure
public import KExclusionFlux.Growth.Line.Clock

/-!
# Infinitely many independent Poisson clocks

`field ν` is the law of independent clocks, one for each `e` in an arbitrary set, with intensities
`ν e`.  Everything that is needed of it follows from Mecke's formula for one ring of one clock
(`lintegral_ring_sum`): a sum over the rings of the clock `e`, of a function of the ring and of all
clocks without this ring, has the mean of an independent ring with intensity `ν e` together with
unchanged clocks.

* `integral_ring_sum`: the same for bounded real functions.
* `ae_forall_ring`: what holds for almost every time and almost all clocks holds almost surely for
  every ring and the clocks without it.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace KExclusionFlux.Growth.Line

variable {E : Type*}

/-- The law of independent Poisson clocks with the intensities `ν e`. -/
noncomputable def field (ν : E → Measure ℝ) : Measure (E → Reading) :=
  Measure.infinitePi fun e ↦ poissonClock (ν e)

instance isProbabilityMeasure_field (ν : E → Measure ℝ) [∀ e, IsFiniteMeasure (ν e)] :
    IsProbabilityMeasure (field ν) := by
  unfold field
  infer_instance

variable [DecidableEq E]

/-- All clocks, without the ring number `i` of the clock `e`. -/
def drop (ω : E → Reading) (e : E) (i : Fin (ω e).1) : E → Reading :=
  Function.update ω e (dropRing (ω e) i)

/-- One of the independent clocks may be replaced by a fresh one. -/
theorem map_update (ν : E → Measure ℝ) [∀ e, IsFiniteMeasure (ν e)] (e : E) :
    ((field ν).prod (poissonClock (ν e))).map (fun p ↦ Function.update p.1 e p.2) = field ν := by
  refine Measure.eq_infinitePi (μ := _) fun s t ht ↦ ?_
  rw [Measure.map_apply measurable_update'
    (MeasurableSet.pi s.countable_toSet fun i hi ↦ ht i (Finset.mem_coe.1 hi))]
  by_cases he : e ∈ s
  · have h1 : (fun p : (E → Reading) × Reading ↦ Function.update p.1 e p.2) ⁻¹' Set.pi s t =
        Set.pi (s.erase e : Finset E) t ×ˢ t e := by
      ext ⟨ω, r⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_erase]
      constructor
      · intro h
        refine ⟨fun i hi ↦ ?_, ?_⟩
        · have h2 := h i hi.2
          rwa [Function.update_of_ne hi.1] at h2
        · have h2 := h e he
          rwa [Function.update_self] at h2
      · rintro ⟨h, hr⟩ i hi
        by_cases h2 : i = e
        · subst h2
          rwa [Function.update_self]
        · rw [Function.update_of_ne h2]
          exact h i ⟨h2, hi⟩
    rw [h1, Measure.prod_prod, field,
      Measure.infinitePi_pi (μ := _) fun i hi ↦ ht i (Finset.mem_of_mem_erase hi)]
    exact Finset.prod_erase_mul s (fun i ↦ poissonClock (ν i) (t i)) he
  · have h1 : (fun p : (E → Reading) × Reading ↦ Function.update p.1 e p.2) ⁻¹' Set.pi s t =
        Set.pi s t ×ˢ Set.univ := by
      ext ⟨ω, r⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Set.mem_univ, and_true]
      refine forall₂_congr fun i hi ↦ ?_
      have h2 : i ≠ e := fun h3 ↦ he (h3 ▸ hi)
      rw [Function.update_of_ne h2]
    rw [h1, Measure.prod_prod, measure_univ, mul_one, field,
      Measure.infinitePi_pi (μ := _) ht]

theorem lintegral_update (ν : E → Measure ℝ) [∀ e, IsFiniteMeasure (ν e)] (e : E)
    {f : (E → Reading) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂field ν =
      ∫⁻ ω, ∫⁻ r, f (Function.update ω e r) ∂poissonClock (ν e) ∂field ν := by
  have h := lintegral_map (μ := (field ν).prod (poissonClock (ν e))) hf
    (measurable_update' (a := e))
  have h1 : Measurable fun p : (E → Reading) × Reading ↦ f (Function.update p.1 e p.2) :=
    hf.comp measurable_update'
  have h2 := lintegral_prod (μ := field ν) (ν := poissonClock (ν e)) _ h1.aemeasurable
  rw [map_update ν e] at h
  exact h.trans h2

/-! ### Sums over the rings of one clock -/

/-- The sum over the rings of the clock `e`, with the reading of this clock as a separate variable. -/
noncomputable def sumAt (Φ : ℝ → (E → Reading) → ℝ≥0∞) (e : E) (r : Reading) (ω : E → Reading) :
    ℝ≥0∞ :=
  ∑ i : Fin r.1, Φ (r.2 i) (Function.update ω e (dropRing r i))

theorem measurable_sumAt {Φ : ℝ → (E → Reading) → ℝ≥0∞} (h : Measurable (Function.uncurry Φ))
    (e : E) : Measurable fun p : Reading × (E → Reading) ↦ sumAt Φ e p.1 p.2 := by
  refine measurable_rings_prod fun k ↦ ?_
  have h1 : ∀ i : Fin k, Measurable fun p : (Fin k → ℝ) × (E → Reading) ↦
      Function.update p.2 e (dropRing ⟨k, p.1⟩ i) := fun i ↦
    measurable_update'.comp (measurable_snd.prodMk ((measurable_dropRing k i).comp measurable_fst))
  have h2 : Measurable fun p : (Fin k → ℝ) × (E → Reading) ↦
      ∑ i : Fin k, Φ (p.1 i) (Function.update p.2 e (dropRing ⟨k, p.1⟩ i)) :=
    Finset.measurable_fun_sum _ fun i _ ↦
      h.comp (((measurable_pi_apply i).comp measurable_fst).prodMk (h1 i))
  exact h2

theorem measurable_ring_sum {Φ : ℝ → (E → Reading) → ℝ≥0∞} (h : Measurable (Function.uncurry Φ))
    (e : E) : Measurable fun ω : E → Reading ↦ ∑ i, Φ ((ω e).2 i) (drop ω e i) := by
  have h1 : Measurable fun ω : E → Reading ↦ (ω e, ω) :=
    (measurable_pi_apply e).prodMk measurable_id
  exact (measurable_sumAt h e).comp h1

/-- **Mecke's formula** for one ring of the clock `e`. -/
theorem lintegral_ring_sum (ν : E → Measure ℝ) [∀ e, IsFiniteMeasure (ν e)] (e : E)
    {Φ : ℝ → (E → Reading) → ℝ≥0∞} (hΦ : Measurable (Function.uncurry Φ)) :
    ∫⁻ ω, ∑ i, Φ ((ω e).2 i) (drop ω e i) ∂field ν = ∫⁻ t, ∫⁻ ω, Φ t ω ∂field ν ∂ν e := by
  have h3 : Measurable fun p : ((E → Reading) × ℝ) × Reading ↦
      Φ p.1.2 (Function.update p.1.1 e p.2) :=
    hΦ.comp ((measurable_snd.comp measurable_fst).prodMk
      (measurable_update'.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  have h4 : ∀ (ω : E → Reading) (r : Reading),
      ∑ i, Φ ((Function.update ω e r e).2 i) (drop (Function.update ω e r) e i) =
        sumAt Φ e r ω := by
    intro ω r
    have h5 : ∀ r' : Reading, sumAt Φ e r' (Function.update ω e r) = sumAt Φ e r' ω := fun r' ↦ by
      unfold sumAt
      simp only [Function.update_idem]
    change sumAt Φ e (Function.update ω e r e) (Function.update ω e r) = _
    rw [h5, Function.update_self]
  calc ∫⁻ ω, ∑ i, Φ ((ω e).2 i) (drop ω e i) ∂field ν
      = ∫⁻ ω, ∫⁻ r, sumAt Φ e r ω ∂poissonClock (ν e) ∂field ν := by
        rw [lintegral_update ν e (measurable_ring_sum hΦ e)]
        simp only [h4]
    _ = ∫⁻ ω, ∫⁻ t, ∫⁻ r, Φ t (Function.update ω e r) ∂poissonClock (ν e) ∂ν e ∂field ν := by
        refine lintegral_congr fun ω ↦ ?_
        exact lintegral_sum_rings (ν e) (fun t r ↦ Φ t (Function.update ω e r))
          (h3.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
    _ = ∫⁻ t, ∫⁻ ω, ∫⁻ r, Φ t (Function.update ω e r) ∂poissonClock (ν e) ∂field ν ∂ν e :=
        lintegral_lintegral_swap h3.lintegral_prod_right'.aemeasurable
    _ = ∫⁻ t, ∫⁻ ω, Φ t ω ∂field ν ∂ν e :=
        lintegral_congr fun t ↦ (lintegral_update ν e (hΦ.comp measurable_prodMk_left)).symm

/-- What holds for almost every time and almost all clocks holds almost surely for every ring of the
clock `e` and the clocks without it. -/
theorem ae_forall_ring (ν : E → Measure ℝ) [∀ e, IsFiniteMeasure (ν e)] (e : E)
    {Q : ℝ → (E → Reading) → Prop} (hQ : MeasurableSet {p : ℝ × (E → Reading) | Q p.1 p.2})
    (h : ∀ᵐ t ∂ν e, ∀ᵐ ω ∂field ν, Q t ω) :
    ∀ᵐ ω ∂field ν, ∀ i, Q ((ω e).2 i) (drop ω e i) := by
  classical
  have h1 : Measurable (Function.uncurry fun (t : ℝ) (ω : E → Reading) ↦
      if Q t ω then (0 : ℝ≥0∞) else 1) := by
    have h2 : Measurable fun p : ℝ × (E → Reading) ↦ if Q p.1 p.2 then (0 : ℝ≥0∞) else 1 :=
      Measurable.ite hQ measurable_const measurable_const
    exact h2
  have h2 : ∫⁻ ω, ∑ i, (if Q ((ω e).2 i) (drop ω e i) then (0 : ℝ≥0∞) else 1) ∂field ν = 0 := by
    rw [lintegral_ring_sum ν e h1]
    have h3 : ∀ᵐ t ∂ν e, ∫⁻ ω, (if Q t ω then (0 : ℝ≥0∞) else 1) ∂field ν = 0 := by
      filter_upwards [h] with t ht
      have h4 : (fun ω ↦ if Q t ω then (0 : ℝ≥0∞) else 1) =ᵐ[field ν] fun _ ↦ 0 := by
        filter_upwards [ht] with ω hω
        exact if_pos hω
      rw [lintegral_congr_ae h4, lintegral_zero]
    rw [lintegral_congr_ae h3, lintegral_zero]
  filter_upwards [(lintegral_eq_zero_iff (measurable_ring_sum h1 e)).1 h2] with ω hω i
  have h4 : ∑ i, (if Q ((ω e).2 i) (drop ω e i) then (0 : ℝ≥0∞) else 1) = 0 := hω
  have h5 := Finset.sum_eq_zero_iff.1 h4 i (Finset.mem_univ i)
  by_contra h6
  rw [if_neg h6] at h5
  exact one_ne_zero h5

/-- Mecke's formula for functions with values in `[0, C]`. -/
theorem integral_ring_sum_of_nonneg (ν : E → Measure ℝ) [∀ e, IsFiniteMeasure (ν e)] (e : E)
    {Φ : ℝ → (E → Reading) → ℝ} (hΦ : Measurable (Function.uncurry Φ)) {C : ℝ}
    (h0 : ∀ t ω, 0 ≤ Φ t ω) (hC : ∀ t ω, Φ t ω ≤ C) :
    Integrable (fun ω : E → Reading ↦ ∑ i, Φ ((ω e).2 i) (drop ω e i)) (field ν) ∧
      ∫ ω, ∑ i, Φ ((ω e).2 i) (drop ω e i) ∂field ν =
        ∫ z, Φ z.1 z.2 ∂(ν e).prod (field ν) := by
  have h1 : Measurable (Function.uncurry fun (t : ℝ) (ω : E → Reading) ↦ ENNReal.ofReal (Φ t ω)) :=
    hΦ.ennreal_ofReal
  have h2 : ∀ ω : E → Reading, ENNReal.ofReal (∑ i, Φ ((ω e).2 i) (drop ω e i)) =
      ∑ i, ENNReal.ofReal (Φ ((ω e).2 i) (drop ω e i)) := fun ω ↦
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦ h0 _ _
  have h3 : ∀ ω : E → Reading, 0 ≤ ∑ i, Φ ((ω e).2 i) (drop ω e i) := fun ω ↦
    Finset.sum_nonneg fun i _ ↦ h0 _ _
  have h4 : Measurable fun ω : E → Reading ↦ ∑ i, Φ ((ω e).2 i) (drop ω e i) := by
    have h5 : (fun ω : E → Reading ↦ ∑ i, Φ ((ω e).2 i) (drop ω e i)) =
        fun ω ↦ (∑ i, ENNReal.ofReal (Φ ((ω e).2 i) (drop ω e i))).toReal := funext fun ω ↦ by
      rw [← h2, ENNReal.toReal_ofReal (h3 ω)]
    rw [h5]
    exact (measurable_ring_sum h1 e).ennreal_toReal
  have h6 : ∫⁻ ω, ENNReal.ofReal (∑ i, Φ ((ω e).2 i) (drop ω e i)) ∂field ν =
      ∫⁻ z, ENNReal.ofReal (Φ z.1 z.2) ∂(ν e).prod (field ν) := by
    rw [lintegral_congr h2, lintegral_ring_sum ν e h1]
    exact (lintegral_prod _ h1.aemeasurable).symm
  have h7 : Integrable (fun z : ℝ × (E → Reading) ↦ Φ z.1 z.2) ((ν e).prod (field ν)) :=
    Integrable.of_bound hΦ.aestronglyMeasurable C (Filter.Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 _ _)]
      exact hC _ _)
  have h8 : ∀ z : ℝ × (E → Reading), 0 ≤ Φ z.1 z.2 := fun z ↦ h0 z.1 z.2
  constructor
  · refine ⟨h4.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall h3), h6,
      ← hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall h8)]
    exact h7.2
  · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h3) h4.aestronglyMeasurable,
      h6, integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h8) h7.1]

/-- **Mecke's formula for bounded real functions.** -/
theorem integral_ring_sum (ν : E → Measure ℝ) [∀ e, IsFiniteMeasure (ν e)] (e : E)
    {Φ : ℝ → (E → Reading) → ℝ} (hΦ : Measurable (Function.uncurry Φ)) {C : ℝ}
    (hC : ∀ t ω, |Φ t ω| ≤ C) :
    Integrable (fun ω : E → Reading ↦ ∑ i, Φ ((ω e).2 i) (drop ω e i)) (field ν) ∧
      ∫ ω, ∑ i, Φ ((ω e).2 i) (drop ω e i) ∂field ν =
        ∫ z, Φ z.1 z.2 ∂(ν e).prod (field ν) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 fun _ ↦ ⟨0, Fin.elim0⟩)
  have hC1 : ∀ t ω, 0 ≤ Φ t ω + C := fun t ω ↦ by linarith [neg_le_of_abs_le (hC t ω)]
  have hC2 : ∀ t ω, Φ t ω + C ≤ C + C := fun t ω ↦ add_le_add (le_of_abs_le (hC t ω)) le_rfl
  obtain ⟨h1, h2⟩ := integral_ring_sum_of_nonneg ν e (Φ := fun t ω ↦ Φ t ω + C) (C := C + C)
    (hΦ.add_const C) hC1 hC2
  obtain ⟨h3, h4⟩ := integral_ring_sum_of_nonneg ν e (Φ := fun _ _ ↦ C) (C := C)
    measurable_const (fun _ _ ↦ hC0) fun _ _ ↦ le_rfl
  have h5 : (fun ω : E → Reading ↦ ∑ i, Φ ((ω e).2 i) (drop ω e i)) =
      fun ω ↦ ∑ i, (Φ ((ω e).2 i) (drop ω e i) + C) - ∑ _i : Fin (ω e).1, C := funext fun ω ↦ by
    rw [Finset.sum_add_distrib, add_sub_cancel_right]
  have h6 : Integrable (fun z : ℝ × (E → Reading) ↦ Φ z.1 z.2) ((ν e).prod (field ν)) :=
    Integrable.of_bound hΦ.aestronglyMeasurable C (Filter.Eventually.of_forall fun z ↦ hC _ _)
  rw [h5]
  refine ⟨h1.sub h3, ?_⟩
  rw [integral_sub h1 h3, h2, h4, integral_add h6 (integrable_const C), add_sub_cancel_right]

end KExclusionFlux.Growth.Line
