/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Apart.Finite
public import Mathlib.Probability.ProductMeasure

set_option autoImplicit false

/-!
# Two events that happen at disjoint places, with infinitely many coordinates

The inequality of van den Berg and Kesten for a countable family of independent coordinates
(`infinitePi_apart_le`). The forcing sets are finite. So the event that `A` and `B` happen apart is
the increasing union of the events with forcing sets inside a finite set `F`, and for each `F` only
the coordinates in `F` matter.
-/

@[expose] public section

open MeasureTheory Set

namespace KExclusionFlux.KExclusion

variable {I X : Type*}

/-- The values on `F` that force the event `A`. -/
def core (A : Set (I → X)) (F : Finset I) : Set (F → X) :=
  {η | ∀ ω : I → X, (∀ i : F, ω i = η i) → ω ∈ A}

theorem restrict_preimage_core_subset (A : Set (I → X)) (F : Finset I) :
    F.restrict ⁻¹' core A F ⊆ A :=
  fun ω hω => hω ω fun _ => rfl

theorem isLowerSet_core [Preorder X] {A : Set (I → X)} (hA : IsLowerSet A) (F : Finset I) :
    IsLowerSet (core A F) := by
  classical
  intro η η' hle hη ω hω
  have h1 : (fun i => if h : i ∈ F then η ⟨i, h⟩ else ω i) ∈ A := hη _ fun i => dif_pos i.2
  have h2 : ∀ i, ω i ≤ if h : i ∈ F then η ⟨i, h⟩ else ω i := fun i => by
    by_cases hi : i ∈ F
    · rw [dif_pos hi]
      exact (hω ⟨i, hi⟩).trans_le (hle ⟨i, hi⟩)
    · rw [dif_neg hi]
  exact hA h2 h1

theorem Forces.restrict {A : Set (I → X)} {F J : Finset I} [DecidableEq I] (hJ : J ⊆ F) {ω : I → X}
    (h : Forces A J ω) : Forces (core A F) (J.subtype (· ∈ F)) (F.restrict ω) :=
  fun _ hη ω' hω' => h ω' fun i hi =>
    (hω' ⟨i, hJ hi⟩).trans (hη ⟨i, hJ hi⟩ (Finset.mem_subtype.2 hi))

/-- **The inequality of van den Berg and Kesten for countably many independent coordinates.** -/
theorem infinitePi_apart_le [Countable I] [LinearOrder X] [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : I → Measure X) [∀ i, IsProbabilityMeasure (P i)]
    {A B : Set (I → X)} (hA : IsLowerSet A) (hB : IsLowerSet B) :
    Measure.infinitePi P (Apart A B) ≤ Measure.infinitePi P A * Measure.infinitePi P B := by
  classical
  obtain ⟨E, hE⟩ : ∃ E : Finset I → Set (I → X), ∀ F ω, ω ∈ E F ↔
      ∃ J J' : Finset I, J ⊆ F ∧ J' ⊆ F ∧ Disjoint J J' ∧ Forces A J ω ∧ Forces B J' ω :=
    ⟨fun F => {ω | ∃ J J' : Finset I, J ⊆ F ∧ J' ⊆ F ∧ Disjoint J J' ∧ Forces A J ω ∧
      Forces B J' ω}, fun F ω => Iff.rfl⟩
  have hU : Apart A B = ⋃ F, E F := by
    ext ω
    rw [mem_iUnion]
    constructor
    · rintro ⟨J, J', h⟩
      exact ⟨J ∪ J', (hE _ _).2
        ⟨J, J', Finset.subset_union_left, Finset.subset_union_right, h⟩⟩
    · rintro ⟨F, hF⟩
      obtain ⟨J, J', -, -, h⟩ := (hE _ _).1 hF
      exact ⟨J, J', h⟩
  have hmono : Monotone E := fun F F' hF ω hω => by
    obtain ⟨J, J', h1, h2, h⟩ := (hE _ _).1 hω
    exact (hE _ _).2 ⟨J, J', h1.trans hF, h2.trans hF, h⟩
  have hpre : ∀ (F : Finset I) (T : Set (F → X)),
      Measure.infinitePi P (F.restrict ⁻¹' T) = Measure.pi (fun i : F => P i) T := fun F T => by
    have h := Measure.infinitePi_map_restrict (μ := P) (I := F)
    have hm : Measurable (F.restrict : (I → X) → F → X) :=
      measurable_pi_iff.2 fun i => measurable_pi_apply (i : I)
    rw [← h, Measure.map_apply hm (Set.to_countable T).measurableSet]
  rw [hU, hmono.measure_iUnion]
  refine iSup_le fun F => ?_
  calc Measure.infinitePi P (E F)
      ≤ Measure.infinitePi P (F.restrict ⁻¹' Apart (core A F) (core B F)) := by
        refine measure_mono fun ω hω => ?_
        obtain ⟨J, J', h1, h2, h3, h4, h5⟩ := (hE _ _).1 hω
        refine ⟨_, _, Finset.disjoint_left.2 fun i hi hi' => ?_, h4.restrict h1, h5.restrict h2⟩
        exact Finset.disjoint_left.1 h3 (Finset.mem_subtype.1 hi) (Finset.mem_subtype.1 hi')
    _ ≤ Measure.pi (fun i : F => P i) (core A F) * Measure.pi (fun i : F => P i) (core B F) := by
        rw [hpre]
        exact measure_apart_le _ (isLowerSet_core hA F) (isLowerSet_core hB F)
    _ = Measure.infinitePi P (F.restrict ⁻¹' core A F) *
          Measure.infinitePi P (F.restrict ⁻¹' core B F) := by rw [hpre, hpre]
    _ ≤ Measure.infinitePi P A * Measure.infinitePi P B :=
        mul_le_mul' (measure_mono (restrict_preimage_core_subset A F))
          (measure_mono (restrict_preimage_core_subset B F))

end KExclusionFlux.KExclusion
