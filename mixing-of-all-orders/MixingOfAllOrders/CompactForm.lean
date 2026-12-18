/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Instances.Matrix
public import MixingOfAllOrders.General

/-!
# Mixing of all orders, with one compact set

In the other files times are far from each other along the filter `farApart`. Here this is put into
the form of the final statements: outside one compact set of times.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `Challenge.lean` and `CompactForm.lean`)

set_option autoImplicit false

open MeasureTheory Filter
open scoped Topology

namespace MixingOfAllOrders

/-- The group `G` acts on the probability space `(Ω, μ)`, and the action
* preserves the measure,
* is continuous: `μ (A ∩ g⁻¹ A)` tends to `μ A` when `g` tends to `1`,
* is mixing: `μ (A ∩ g⁻¹ B)` tends to `μ A * μ B` when `g` leaves every compact set. -/
structure IsContinuousMixing (G : Type*) {Ω : Type*} [Group G] [TopologicalSpace G]
    [MulAction G Ω] [MeasurableSpace Ω] (μ : Measure Ω) : Prop where
  measurePreserving : ∀ g : G, MeasurePreserving (fun x : Ω => g • x) μ μ
  continuous : ∀ A : Set Ω, MeasurableSet A →
    Tendsto (fun g : G => μ (A ∩ (fun x => g • x) ⁻¹' A)) (𝓝 1) (𝓝 (μ A))
  mixing : ∀ A B : Set Ω, MeasurableSet A → MeasurableSet B →
    Tendsto (fun g : G => μ (A ∩ (fun x => g • x) ⁻¹' B)) (cocompact G) (𝓝 (μ A * μ B))

/-- For any number `k` of events `A i` and any error `ε` there is a compact set `K` of times such
that the events, looked at at times `g i` with `g i * (g j)⁻¹ ∉ K` for `i ≠ j`, are independent up
to the error `ε`. -/
def IsMixingOfAllOrders (G : Type*) {Ω : Type*} [Group G] [TopologicalSpace G]
    [MulAction G Ω] [MeasurableSpace Ω] (μ : Measure Ω) : Prop :=
  ∀ (k : ℕ) (A : Fin k → Set Ω), (∀ i, MeasurableSet (A i)) → ∀ ε : ℝ, 0 < ε →
    ∃ K : Set G, IsCompact K ∧ ∀ g : Fin k → G, (∀ i j, i ≠ j → g i * (g j)⁻¹ ∉ K) →
      |μ.real (⋂ i, (fun x => g i • x) ⁻¹' A i) - ∏ i, μ.real (A i)| < ε

-- END SHARED BLOCK

/-- What holds for tuples of times far from each other holds outside one compact set. -/
lemma exists_isCompact_of_farApart {G : Type*} [Group G] [TopologicalSpace G] {k : ℕ}
    {p : (Fin k → G) → Prop} (h : ∀ᶠ a in farApart G k, p a) :
    ∃ K : Set G, IsCompact K ∧
      ∀ a : Fin k → G, (∀ i j, i ≠ j → a i * (a j)⁻¹ ∉ K) → p a := by
  let S : Set G → Set (Fin k → G) := fun K => {a | ∀ i j, i ≠ j → a i * (a j)⁻¹ ∉ K}
  have hle : (⨅ K ∈ {K : Set G | IsCompact K}, 𝓟 (S K)) ≤ farApart G k := by
    unfold farApart
    refine le_iInf fun i => le_iInf fun j => le_iInf fun hij => tendsto_iff_comap.1 ?_
    refine hasBasis_cocompact.tendsto_right_iff.2 fun C hC => ?_
    have h1 : S C ∈ ⨅ K ∈ {K : Set G | IsCompact K}, 𝓟 (S K) :=
      mem_iInf_of_mem C (mem_iInf_of_mem hC (mem_principal_self _))
    filter_upwards [h1] with a ha
    have ha' : ∀ i j, i ≠ j → a i * (a j)⁻¹ ∉ C := ha
    exact Set.mem_compl (ha' i j hij)
  have hdir : DirectedOn ((fun K => 𝓟 (S K)) ⁻¹'o (· ≥ ·)) {K : Set G | IsCompact K} := by
    intro K₁ h₁ K₂ h₂
    have h₁' : IsCompact K₁ := h₁
    have h₂' : IsCompact K₂ := h₂
    refine ⟨K₁ ∪ K₂, ?_, ?_, ?_⟩
    · exact h₁'.union h₂'
    · change 𝓟 (S (K₁ ∪ K₂)) ≤ 𝓟 (S K₁)
      refine principal_mono.2 fun a ha => ?_
      have ha' : ∀ i j, i ≠ j → a i * (a j)⁻¹ ∉ K₁ ∪ K₂ := ha
      have h3 : ∀ i j, i ≠ j → a i * (a j)⁻¹ ∉ K₁ := fun i j hij hK =>
        ha' i j hij (Set.mem_union_left K₂ hK)
      exact h3
    · change 𝓟 (S (K₁ ∪ K₂)) ≤ 𝓟 (S K₂)
      refine principal_mono.2 fun a ha => ?_
      have ha' : ∀ i j, i ≠ j → a i * (a j)⁻¹ ∉ K₁ ∪ K₂ := ha
      have h3 : ∀ i j, i ≠ j → a i * (a j)⁻¹ ∉ K₂ := fun i j hij hK =>
        ha' i j hij (Set.mem_union_right K₁ hK)
      exact h3
  have hmem : {a | p a} ∈ ⨅ K ∈ {K : Set G | IsCompact K}, 𝓟 (S K) := hle h
  obtain ⟨K, hK, hp⟩ := (mem_biInf_of_directed hdir ⟨∅, isCompact_empty⟩).1 hmem
  refine ⟨K, hK, fun a ha => ?_⟩
  have h4 : a ∈ S K := ha
  exact mem_principal.1 hp h4

/-- Mixing of all orders along the filter `farApart` is mixing of all orders. -/
lemma isMixingOfAllOrders_of_tendsto {G Ω : Type*} [Group G] [TopologicalSpace G]
    [MulAction G Ω] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (h : ∀ (k : ℕ) (A : Fin k → Set Ω), (∀ i, MeasurableSet (A i)) →
      Tendsto (fun a : Fin k → G => μ (⋂ i, (fun x => a i • x) ⁻¹' A i)) (farApart G k)
        (𝓝 (∏ i, μ (A i)))) :
    IsMixingOfAllOrders G μ := by
  intro k A hA ε hε
  have h1 := Metric.tendsto_nhds.1 (tendsto_prod_iff_real.1 (h k A hA)) ε hε
  obtain ⟨K, hK, h2⟩ := exists_isCompact_of_farApart h1
  refine ⟨K, hK, fun g hg => ?_⟩
  have h3 := h2 g hg
  rw [Real.dist_eq] at h3
  exact h3

end MixingOfAllOrders
