/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch4.ReimerProduct

/-!
# Chapter 4: Reimer's inequality for events of finitely many types in a product measure

An event which depends on finitely many types of each coordinate: disjoint occurrence of `A` and
`B` has at most the product of their probabilities.
-/

@[expose] public section

set_option autoImplicit false

open Finset MeasureTheory

namespace ProximityRoutesKPZ
namespace Ch4

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
  [∀ i, DecidableEq (α i)] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]

/-- The probability of an event of types is its weight. -/
lemma measureReal_types (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : ∀ i, X i → α i} (hf : ∀ i, Measurable (f i)) (E : Finset (∀ i, α i)) :
    (Measure.pi μ).real {x | (fun i => f i (x i)) ∈ E}
      = weight (fun i a => (μ i).real (f i ⁻¹' {a})) E := by
  have e : {x : ∀ i, X i | (fun i => f i (x i)) ∈ E}
      = ⋃ a ∈ E, Set.univ.pi fun i => f i ⁻¹' {a i} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_univ_pi, Set.mem_preimage,
      Set.mem_singleton_iff, exists_prop]
    constructor
    · intro h
      exact ⟨_, h, fun i => rfl⟩
    · rintro ⟨a, ha, h⟩
      have : (fun i => f i (x i)) = a := funext h
      rw [this]
      exact ha
  rw [e, measureReal_biUnion_finset]
  · refine sum_congr rfl fun a _ => ?_
    rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    rfl
  · intro a _ b _ ne
    refine Set.disjoint_left.2 fun x ha hb => ne (funext fun i => ?_)
    rw [Set.mem_univ_pi] at ha hb
    exact (Set.mem_singleton_iff.1 (ha i)).symm.trans (Set.mem_singleton_iff.1 (hb i))
  · exact fun a _ => MeasurableSet.univ_pi fun i => hf i (measurableSet_singleton _)

/-- **Reimer's inequality** for a product measure and events given by finitely many types. -/
theorem reimer_types (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : ∀ i, X i → α i} (hf : ∀ i, Measurable (f i)) (onto : ∀ i, Function.Surjective (f i))
    (A B : Finset (∀ i, α i)) :
    (Measure.pi μ).real {x | ∃ K J : Finset ι, Disjoint K J
        ∧ (∀ y : ∀ i, X i, (∀ i ∈ K, y i = x i) → (fun i => f i (y i)) ∈ A)
        ∧ (∀ y : ∀ i, X i, (∀ i ∈ J, y i = x i) → (fun i => f i (y i)) ∈ B)}
      ≤ (Measure.pi μ).real {x | (fun i => f i (x i)) ∈ A}
        * (Measure.pi μ).real {x | (fun i => f i (x i)) ∈ B} := by
  classical
  set w : ∀ i, α i → ℝ := fun i a => (μ i).real (f i ⁻¹' {a}) with hw
  have w1 : ∀ i, ∑ a, w i a = 1 := by
    intro i
    simp only [hw]
    rw [sum_measureReal_preimage_singleton univ fun a _ => hf i (measurableSet_singleton a),
      coe_univ, Set.preimage_univ, probReal_univ]
  set D : Finset (∀ i, α i) := univ.filter fun a => ∃ K J : Finset ι, Disjoint K J
    ∧ ForcesPi A a K ∧ ForcesPi B a J with hD
  have sub : {x : ∀ i, X i | ∃ K J : Finset ι, Disjoint K J
        ∧ (∀ y : ∀ i, X i, (∀ i ∈ K, y i = x i) → (fun i => f i (y i)) ∈ A)
        ∧ (∀ y : ∀ i, X i, (∀ i ∈ J, y i = x i) → (fun i => f i (y i)) ∈ B)}
      ⊆ {x | (fun i => f i (x i)) ∈ D} := by
    rintro x ⟨K, J, dis, hA, hB⟩
    have force : ∀ (E : Finset (∀ i, α i)) (K : Finset ι),
        (∀ y : ∀ i, X i, (∀ i ∈ K, y i = x i) → (fun i => f i (y i)) ∈ E) →
        ForcesPi E (fun i => f i (x i)) K := by
      intro E K h a ha
      choose y hy using fun i => onto i (a i)
      have := h (fun i => if i ∈ K then x i else y i) fun i hi => if_pos hi
      have eq : (fun i => f i (if i ∈ K then x i else y i)) = a := by
        funext i
        split
        · rename_i hi
          exact (ha i hi).symm
        · exact hy i
      rwa [eq] at this
    exact mem_filter.2 ⟨mem_univ _, K, J, dis, force A K hA, force B J hB⟩
  refine (measureReal_mono sub).trans ?_
  rw [measureReal_types μ hf, measureReal_types μ hf, measureReal_types μ hf]
  exact reimer_pi w (fun _ _ => measureReal_nonneg) w1 A B D fun a ha => (mem_filter.1 ha).2

end Ch4
end ProximityRoutesKPZ
