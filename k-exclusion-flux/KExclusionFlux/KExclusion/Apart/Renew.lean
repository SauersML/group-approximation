/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Defs
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.Probability.ProductMeasure

set_option autoImplicit false

/-!
# New clocks in a region

Take independent random coordinates `ω i`, an independent copy `ω'` of all of them, and a set `W` of
indices. `renewOn W ω ω'` has the new values on `W` and the old ones elsewhere. It has the same law
as `ω`, and what `ω` had on `W` is independent of it: exchanging the values of the two copies on `W`
preserves their joint law (`measurePreserving_exchange`).

* `measure_inter_mul_le`: let `E` be an event for the coordinates in `W`. If for every `ω` in `E`
  and `F` all new coordinates in `G` lead to `F'`, then `P (E ∩ F) * P G ≤ P E * P F'`. So a rare
  event `E` in a region stays rare together with an event `F` elsewhere, as long as `F` nearly
  survives when the region is renewed.
* `mul_measure_le_of_renew`: if from every `ω` in `F` one gets to `F'` with probability at least `g`
  by new coordinates in `W`, then `g * P F ≤ P F'`.
* `blockLaw_inter_mul_le`, `mul_blockLaw_le_of_renew`: the same for the clocks of K-exclusion.

No event has to be measurable.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace KExclusionFlux.KExclusion

variable {I : Type*} {X : I → Type*}

open scoped Classical in
/-- The values of `ω'` on `W`, and those of `ω` elsewhere. -/
noncomputable def renewOn (W : Set I) (ω ω' : ∀ i, X i) : ∀ i, X i :=
  fun i ↦ if i ∈ W then ω' i else ω i

theorem renewOn_of_mem {W : Set I} {i : I} (h : i ∈ W) (ω ω' : ∀ i, X i) :
    renewOn W ω ω' i = ω' i :=
  if_pos h

theorem renewOn_of_notMem {W : Set I} {i : I} (h : i ∉ W) (ω ω' : ∀ i, X i) :
    renewOn W ω ω' i = ω i :=
  if_neg h

theorem renewOn_renewOn (W : Set I) (ω ω' : ∀ i, X i) :
    renewOn W (renewOn W ω ω') (renewOn W ω' ω) = ω := by
  funext i
  by_cases h : i ∈ W
  · rw [renewOn_of_mem h, renewOn_of_mem h]
  · rw [renewOn_of_notMem h, renewOn_of_notMem h]

variable [∀ i, MeasurableSpace (X i)]

theorem measurable_renewOn (W : Set I) :
    Measurable fun p : (∀ i, X i) × ∀ i, X i ↦ renewOn W p.1 p.2 := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  by_cases h : i ∈ W
  · have e : (fun p : (∀ i, X i) × ∀ i, X i ↦ renewOn W p.1 p.2 i) = fun p ↦ p.2 i :=
      funext fun p ↦ renewOn_of_mem h p.1 p.2
    rw [e]
    exact (measurable_pi_apply i).comp measurable_snd
  · have e : (fun p : (∀ i, X i) × ∀ i, X i ↦ renewOn W p.1 p.2 i) = fun p ↦ p.1 i :=
      funext fun p ↦ renewOn_of_notMem h p.1 p.2
    rw [e]
    exact (measurable_pi_apply i).comp measurable_fst

/-- Two copies exchange their values on `W`. -/
noncomputable def exchange (W : Set I) :
    ((∀ i, X i) × ∀ i, X i) ≃ᵐ (∀ i, X i) × ∀ i, X i where
  toFun p := (renewOn W p.1 p.2, renewOn W p.2 p.1)
  invFun p := (renewOn W p.1 p.2, renewOn W p.2 p.1)
  left_inv p := Prod.ext (renewOn_renewOn W p.1 p.2) (renewOn_renewOn W p.2 p.1)
  right_inv p := Prod.ext (renewOn_renewOn W p.1 p.2) (renewOn_renewOn W p.2 p.1)
  measurable_toFun :=
    (measurable_renewOn W).prodMk ((measurable_renewOn W).comp measurable_swap)
  measurable_invFun :=
    (measurable_renewOn W).prodMk ((measurable_renewOn W).comp measurable_swap)

theorem exchange_apply (W : Set I) (p : (∀ i, X i) × ∀ i, X i) :
    exchange W p = (renewOn W p.1 p.2, renewOn W p.2 p.1) :=
  rfl

variable (P : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)]

/-- Conditions on two disjoint finite sets of coordinates. -/
theorem infinitePi_two_boxes {s s' : Finset I} (hs : Disjoint s s') {t t' : ∀ i, Set (X i)}
    (ht : ∀ i, MeasurableSet (t i)) (ht' : ∀ i, MeasurableSet (t' i)) :
    Measure.infinitePi P {ω | (∀ i ∈ s, ω i ∈ t i) ∧ ∀ i ∈ s', ω i ∈ t' i} =
      (∏ i ∈ s, P i (t i)) * ∏ i ∈ s', P i (t' i) := by
  classical
  have h1 : {ω : ∀ i, X i | (∀ i ∈ s, ω i ∈ t i) ∧ ∀ i ∈ s', ω i ∈ t' i} =
      Set.pi ((s ∪ s' : Finset I) : Set I) fun i ↦ if i ∈ s then t i else t' i := by
    ext ω
    constructor
    · rintro ⟨h2, h3⟩ i hi
      change ω i ∈ (if i ∈ s then t i else t' i)
      by_cases h4 : i ∈ s
      · rw [if_pos h4]
        exact h2 i h4
      · rw [if_neg h4]
        exact h3 i ((Finset.mem_union.1 (Finset.mem_coe.1 hi)).resolve_left h4)
    · intro h2
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · have h3 : ω i ∈ (if i ∈ s then t i else t' i) :=
          h2 i (Finset.mem_coe.2 (Finset.mem_union_left s' hi))
        rwa [if_pos hi] at h3
      · have h3 : ω i ∈ (if i ∈ s then t i else t' i) :=
          h2 i (Finset.mem_coe.2 (Finset.mem_union_right s hi))
        rwa [if_neg fun h4 ↦ Finset.disjoint_left.1 hs h4 hi] at h3
  have h2 : ∀ i ∈ s ∪ s', MeasurableSet (if i ∈ s then t i else t' i) := by
    intro i _
    by_cases h4 : i ∈ s
    · rw [if_pos h4]
      exact ht i
    · rw [if_neg h4]
      exact ht' i
  rw [h1, Measure.infinitePi_pi (μ := P) h2, Finset.prod_union hs]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi ↦ ?_)
    (Finset.prod_congr rfl fun i hi ↦ ?_)
  · rw [if_pos hi]
  · rw [if_neg fun h4 ↦ Finset.disjoint_left.1 hs h4 hi]

/-- **Two independent copies may exchange their values on any set of coordinates.** -/
theorem measurePreserving_exchange (W : Set I) :
    MeasurePreserving (exchange W) ((Measure.infinitePi P).prod (Measure.infinitePi P))
      ((Measure.infinitePi P).prod (Measure.infinitePi P)) := by
  classical
  refine ⟨(exchange W).measurable, ?_⟩
  have hpi : IsPiSystem (squareCylinders fun i ↦ {s : Set (X i) | MeasurableSet s}) :=
    isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet)
      fun _ ↦ MeasurableSet.univ
  have huniv : (univ : Set (∀ i, X i)) ∈
      squareCylinders fun i ↦ {s : Set (X i) | MeasurableSet s} :=
    ⟨∅, fun _ ↦ univ, fun _ _ ↦ MeasurableSet.univ, by rw [Finset.coe_empty, Set.empty_pi]⟩
  obtain ⟨hspan⟩ : Nonempty ((Measure.infinitePi P).FiniteSpanningSetsIn
      (squareCylinders fun i ↦ {s : Set (X i) | MeasurableSet s})) :=
    ⟨⟨fun _ ↦ univ, fun _ ↦ huniv, fun _ ↦ measure_lt_top _ _, iUnion_const _⟩⟩
  refine (Measure.prod_eq_generateFrom generateFrom_squareCylinders generateFrom_squareCylinders
    hpi hpi hspan hspan ?_).symm
  rintro _ ⟨s, t, ht, rfl⟩ _ ⟨s', t', ht', rfl⟩
  have ht1 : ∀ i, MeasurableSet (t i) := fun i ↦ ht i (mem_univ i)
  have ht1' : ∀ i, MeasurableSet (t' i) := fun i ↦ ht' i (mem_univ i)
  have h1 : exchange W ⁻¹' ((s : Set I).pi t ×ˢ (s' : Set I).pi t') =
      {ω | (∀ i ∈ s.filter (· ∉ W), ω i ∈ t i) ∧ ∀ i ∈ s'.filter (· ∈ W), ω i ∈ t' i} ×ˢ
        {ω | (∀ i ∈ s.filter (· ∈ W), ω i ∈ t i) ∧ ∀ i ∈ s'.filter (· ∉ W), ω i ∈ t' i} := by
    ext ⟨ω, ω'⟩
    constructor
    · rintro ⟨h2, h3⟩
      refine ⟨⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · obtain ⟨h4, h5⟩ := Finset.mem_filter.1 hi
        have h6 : renewOn W ω ω' i ∈ t i := h2 i h4
        rwa [renewOn_of_notMem h5] at h6
      · obtain ⟨h4, h5⟩ := Finset.mem_filter.1 hi
        have h6 : renewOn W ω' ω i ∈ t' i := h3 i h4
        rwa [renewOn_of_mem h5] at h6
      · obtain ⟨h4, h5⟩ := Finset.mem_filter.1 hi
        have h6 : renewOn W ω ω' i ∈ t i := h2 i h4
        rwa [renewOn_of_mem h5] at h6
      · obtain ⟨h4, h5⟩ := Finset.mem_filter.1 hi
        have h6 : renewOn W ω' ω i ∈ t' i := h3 i h4
        rwa [renewOn_of_notMem h5] at h6
    · rintro ⟨⟨h2, h3⟩, h4, h5⟩
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · change renewOn W ω ω' i ∈ t i
        by_cases h6 : i ∈ W
        · rw [renewOn_of_mem h6]
          exact h4 i (Finset.mem_filter.2 ⟨hi, h6⟩)
        · rw [renewOn_of_notMem h6]
          exact h2 i (Finset.mem_filter.2 ⟨hi, h6⟩)
      · change renewOn W ω' ω i ∈ t' i
        by_cases h6 : i ∈ W
        · rw [renewOn_of_mem h6]
          exact h3 i (Finset.mem_filter.2 ⟨hi, h6⟩)
        · rw [renewOn_of_notMem h6]
          exact h5 i (Finset.mem_filter.2 ⟨hi, h6⟩)
  have hd : ∀ u u' : Finset I, Disjoint (u.filter (· ∉ W)) (u'.filter (· ∈ W)) := fun u u' ↦
    Finset.disjoint_left.2 fun i h2 h3 ↦ (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h3).2
  have hsplit : ∀ (u : Finset I) (f : I → ℝ≥0∞),
      (∏ i ∈ u.filter (· ∈ W), f i) * ∏ i ∈ u.filter (· ∉ W), f i = ∏ i ∈ u, f i := fun u f ↦
    Finset.prod_filter_mul_prod_filter_not u (· ∈ W) f
  rw [(exchange W).map_apply, h1, Measure.prod_prod,
    infinitePi_two_boxes P (hd s s') ht1 ht1', infinitePi_two_boxes P (hd s' s).symm ht1 ht1',
    Measure.infinitePi_pi (μ := P) fun i _ ↦ ht1 i, Measure.infinitePi_pi (μ := P) fun i _ ↦ ht1' i,
    ← hsplit s fun i ↦ P i (t i), ← hsplit s' fun i ↦ P i (t' i)]
  ring

/-- **A rare event in a region, together with an event that survives new coordinates there.** -/
theorem measure_inter_mul_le (W : Set I) {E F G F' : Set (∀ i, X i)}
    (hE : ∀ ω ω' : ∀ i, X i, (∀ i ∈ W, ω i = ω' i) → ω ∈ E → ω' ∈ E)
    (h : ∀ ω ∈ E ∩ F, ∀ ω' ∈ G, renewOn W ω ω' ∈ F') :
    Measure.infinitePi P (E ∩ F) * Measure.infinitePi P G ≤
      Measure.infinitePi P E * Measure.infinitePi P F' := by
  have h1 : (E ∩ F) ×ˢ G ⊆ exchange W ⁻¹' (F' ×ˢ E) := by
    rintro ⟨ω, ω'⟩ ⟨h2, h3⟩
    exact ⟨h ω h2 ω' h3, hE ω (renewOn W ω' ω) (fun i hi ↦ (renewOn_of_mem hi ω' ω).symm) h2.1⟩
  have h2 := measure_mono (μ := (Measure.infinitePi P).prod (Measure.infinitePi P)) h1
  rw [(measurePreserving_exchange P W).measure_preimage_equiv, Measure.prod_prod,
    Measure.prod_prod] at h2
  rwa [mul_comm (Measure.infinitePi P E)]

/-- **New coordinates lead from `F` to `F'` with probability at least `g`.** -/
theorem mul_measure_le_of_renew (W : Set I) {F F' : Set (∀ i, X i)} {g : ℝ≥0∞}
    (h : ∀ ω ∈ F, g ≤ Measure.infinitePi P {ω' | renewOn W ω ω' ∈ F'}) :
    g * Measure.infinitePi P F ≤ Measure.infinitePi P F' := by
  obtain ⟨T, hT⟩ : ∃ T, T = toMeasurable (Measure.infinitePi P) F' := ⟨_, rfl⟩
  have hTm : MeasurableSet T := by
    rw [hT]
    exact measurableSet_toMeasurable _ _
  have hFT : F' ⊆ T := by
    rw [hT]
    exact subset_toMeasurable _ _
  have hTF : Measure.infinitePi P T = Measure.infinitePi P F' := by
    rw [hT]
    exact measure_toMeasurable F'
  have hS : MeasurableSet {p : (∀ i, X i) × ∀ i, X i | renewOn W p.1 p.2 ∈ T} :=
    measurable_renewOn W hTm
  have h1 : exchange W ⁻¹' (T ×ˢ univ) = {p : (∀ i, X i) × ∀ i, X i | renewOn W p.1 p.2 ∈ T} := by
    ext p
    exact ⟨fun h2 ↦ h2.1, fun h2 ↦ ⟨h2, mem_univ _⟩⟩
  have h2 := (measurePreserving_exchange P W).measure_preimage_equiv (T ×ˢ univ)
  rw [h1, Measure.prod_prod, measure_univ, mul_one, Measure.prod_apply hS, hTF] at h2
  rw [← h2]
  refine le_trans ?_ (mul_meas_ge_le_lintegral (measurable_measure_prodMk_left hS) g)
  refine mul_le_mul' le_rfl (measure_mono fun ω hω ↦ ?_)
  exact (h ω hω).trans (measure_mono fun ω' hω' ↦ hFT hω')

namespace Price

/-- A rare event for the clocks of a region, together with an event that survives new clocks. -/
theorem blockLaw_inter_mul_le (W : Set (ℤ × ℕ)) {E F G F' : Set Blocks}
    (hE : ∀ ω ω' : Blocks, (∀ e ∈ W, ω e = ω' e) → ω ∈ E → ω' ∈ E)
    (h : ∀ ω ∈ E ∩ F, ∀ ω' ∈ G, renewOn W ω ω' ∈ F') :
    blockLaw (E ∩ F) * blockLaw G ≤ blockLaw E * blockLaw F' := by
  unfold blockLaw Growth.Line.field
  exact measure_inter_mul_le _ W hE h

/-- New clocks in a region lead from `F` to `F'` with probability at least `g`. -/
theorem mul_blockLaw_le_of_renew (W : Set (ℤ × ℕ)) {F F' : Set Blocks} {g : ℝ≥0∞}
    (h : ∀ ω ∈ F, g ≤ blockLaw {ω' | renewOn W ω ω' ∈ F'}) : g * blockLaw F ≤ blockLaw F' := by
  unfold blockLaw Growth.Line.field at h ⊢
  exact mul_measure_le_of_renew _ W h

end Price

end KExclusionFlux.KExclusion
