/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import JewettKriegerFreeGroups.Defs

/-!
# Three facts about uniquely ergodic models

* `hasUniquelyErgodicModel_self`: a uniquely ergodic action is its own model.
* `HasUniquelyErgodicModel.compact`: a model on a compact metrizable space is a model on a compact
  Hausdorff space.
* `HasUniquelyErgodicModel.ergodic`: only ergodic actions have uniquely ergodic models.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology TopologicalSpace ProbabilityTheory
open scoped Pointwise symmDiff

namespace JewettKriegerFreeGroups

universe u v w

/-- An action has a uniquely ergodic model if it is itself uniquely ergodic. -/
theorem hasUniquelyErgodicModel_self (G : Type u) [Group G] {Y : Type v} [TopologicalSpace Y]
    [CompactSpace Y] [MetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y] [MulAction G Y]
    [ContinuousConstSMul G Y] (ν : Measure Y) (h : IsTheOnlyInvariantMeasure G ν) :
    HasUniquelyErgodicModel.{u, v, v} G ν :=
  ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ν, h, id, id, MeasurePreserving.id ν, MeasurePreserving.id ν,
    ae_of_all _ fun _ => rfl, ae_of_all _ fun _ => rfl, fun _ => ae_of_all _ fun _ => rfl⟩

/-- A model on a compact metrizable space is a model on a compact Hausdorff space. -/
theorem HasUniquelyErgodicModel.compact {G : Type u} [Group G] {X : Type w} [MeasurableSpace X]
    [MulAction G X] {μ : Measure X} (h : HasUniquelyErgodicModel.{u, v, w} G μ) :
    HasUniquelyErgodicCompactModel.{u, v, w} G μ := by
  obtain ⟨Y, _, _, _, _, _, _, _, ν, ⟨hp, hi, hu⟩, hiso⟩ := h
  exact ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ν, inferInstance, hp, hi, fun ν' _ h1 h2 => hu ν' h1 h2, hiso⟩

section Ergodic

variable {G : Type u} [Group G] {X : Type w} [MeasurableSpace X] [MulAction G X]
  [MeasurableConstSMul G X] {μ : Measure X} [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ]

omit [MeasurableConstSMul G X] in
/-- **Only ergodic actions have uniquely ergodic models.** So the question about all
measure-preserving actions is a question about ergodic ones. -/
theorem HasUniquelyErgodicModel.ergodic (h : HasUniquelyErgodicModel.{u, v, w} G μ) :
    ErgodicSMul G X μ := by
  obtain ⟨Y, _, _, _, _, _, _, _, ν, ⟨-, -, hν⟩, φ, ψ, hφ, hψ, hψφ, -, heq⟩ := h
  refine ⟨fun {s} hs hinv => ?_⟩
  rw [eventuallyEmptyOrUniv_iff]
  by_cases h0 : μ s = 0
  · exact Or.inr (measure_eq_zero_iff_ae_notMem.mp h0)
  refine Or.inl ?_
  have hprob : IsProbabilityMeasure (μ[|s]) := cond_isProbabilityMeasure h0
  have hφm := hφ.measurable
  -- the image of the normalised restriction of `μ` to `s` is an invariant measure
  have hν' : (μ[|s]).map φ = ν := by
    refine hν ((μ[|s]).map φ) inferInstance ⟨fun g t ht => ?_⟩
    have hgm : Measurable fun y : Y => g • y := (continuous_const_smul g).measurable
    have hU : MeasurableSet (φ ⁻¹' t) := hφm ht
    rw [Measure.map_apply hφm (hgm ht), Measure.map_apply hφm ht, cond_apply hs, cond_apply hs]
    congr 1
    calc μ (s ∩ φ ⁻¹' ((fun y => g • y) ⁻¹' t))
        = μ ((fun x => g • x) ⁻¹' (s ∩ φ ⁻¹' t)) := by
          refine measure_congr (Filter.eventuallyEqSet_iff.mpr ?_)
          filter_upwards [heq g, Filter.eventuallyEqSet_iff.mp (hinv g)] with x hx hxs
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨hxs.mpr h1, ?_⟩
            change φ (g • x) ∈ t
            rw [hx]
            exact h2
          · rintro ⟨h1, h2⟩
            refine ⟨hxs.mp h1, ?_⟩
            change g • φ x ∈ t
            rw [← hx]
            exact h2
      _ = μ (s ∩ φ ⁻¹' t) := measure_preimage_smul_of_nullMeasurableSet
          (hs.inter hU).nullMeasurableSet g
  -- so the complement of `s` is null
  have hc : μ sᶜ = 0 := by
    have hψs : MeasurableSet (ψ ⁻¹' sᶜ) := hψ.measurable hs.compl
    have h1 : ν (ψ ⁻¹' sᶜ) = μ sᶜ := hψ.measure_preimage hs.compl.nullMeasurableSet
    rw [← h1, ← hν', Measure.map_apply hφm hψs, cond_apply hs]
    have h2 : μ (s ∩ φ ⁻¹' (ψ ⁻¹' sᶜ)) = 0 := by
      refine measure_mono_null (t := {x | ¬ψ (φ x) = x}) (fun x hx => ?_) (ae_iff.mp hψφ)
      intro hx'
      have h3 : ψ (φ x) ∈ sᶜ := hx.2
      rw [hx'] at h3
      exact h3 hx.1
    rw [h2, mul_zero]
  exact (measure_eq_zero_iff_ae_notMem.mp hc).mono fun _ hx => by simpa using hx

end Ergodic

end JewettKriegerFreeGroups
