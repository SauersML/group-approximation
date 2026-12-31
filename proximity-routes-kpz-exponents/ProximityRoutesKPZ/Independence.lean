/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Campbell

/-!
# The points in disjoint regions are independent
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace ProximityRoutesKPZ

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {ω : Ω → Set ℂ}

/-- The bounded Borel subsets of `U`. -/
abbrev Inside (U : Set ℂ) : Type :=
  {A : Set ℂ // MeasurableSet A ∧ Bornology.IsBounded A ∧ A ⊆ U}

/-- The number of points of a set is the sum of the numbers in the atoms inside it. -/
lemma ncard_eq_sum_atom {k : ℕ} (A : Fin k → Set ℂ) (S : Set ℂ) (i : Fin k)
    (hS : (S ∩ A i).Finite) :
    (S ∩ A i).ncard = ∑ T ∈ Finset.univ.filter
      (fun T : {T : Finset (Fin k) // T.Nonempty} => i ∈ T.1), (S ∩ atom A T).ncard := by
  classical
  have hF : ∀ T : {T : Finset (Fin k) // T.Nonempty}, i ∈ T.1 → (S ∩ atom A T).Finite :=
    fun T hi => hS.subset fun z hz => ⟨hz.1, (hz.2 i).2 hi⟩
  have hU : S ∩ A i = ⋃ T ∈ (Finset.univ.filter
      (fun T : {T : Finset (Fin k) // T.Nonempty} => i ∈ T.1) : Set _), S ∩ atom A T := by
    ext z
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_setOf_eq, mem_iUnion,
      exists_prop, mem_inter_iff]
    constructor
    · rintro ⟨hz, hA⟩
      have hne : (Finset.univ.filter fun j => z ∈ A j).Nonempty :=
        ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hA⟩⟩
      refine ⟨⟨_, hne⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hA⟩, hz, fun j => ?_⟩
      simp
    · rintro ⟨T, hi, hz, hA⟩
      exact ⟨hz, (hA i).2 hi⟩
  rw [hU, Set.Finite.ncard_biUnion (Finset.finite_toSet _), finsum_mem_coe_finset]
  · intro T hT
    exact hF T (by simpa using hT)
  · intro T _ T' _ hne
    exact (pairwise_disjoint_atom A hne).mono inter_subset_right inter_subset_right

/-- Finitely many sets in `U` and finitely many outside have independent numbers of points. -/
lemma IsPoissonProcess.indepFun_fin [IsProbabilityMeasure P] (h : IsPoissonProcess P ω)
    (U : Set ℂ) {k l : ℕ} (A : Fin k → Set ℂ) (B : Fin l → Set ℂ)
    (hA : ∀ i, MeasurableSet (A i) ∧ Bornology.IsBounded (A i) ∧ A i ⊆ U)
    (hB : ∀ i, MeasurableSet (B i) ∧ Bornology.IsBounded (B i) ∧ B i ⊆ Uᶜ) :
    IndepFun (fun a i => (ω a ∩ A i).ncard) (fun a i => (ω a ∩ B i).ncard) P := by
  classical
  have hAsub : ∀ T, atom A T ⊆ U := by
    intro T z hz
    obtain ⟨j, hj⟩ := T.2
    exact (hA j).2.2 ((hz j).2 hj)
  have hBsub : ∀ T, atom B T ⊆ Uᶜ := by
    intro T z hz
    obtain ⟨j, hj⟩ := T.2
    exact (hB j).2.2 ((hz j).2 hj)
  set C : {T : Finset (Fin k) // T.Nonempty} ⊕ {T : Finset (Fin l) // T.Nonempty} → Set ℂ :=
    Sum.elim (atom A) (atom B) with hC
  have hCm : ∀ i, MeasurableSet (C i) := by
    rintro (T | T)
    · exact measurableSet_atom A (fun i => (hA i).1) T
    · exact measurableSet_atom B (fun i => (hB i).1) T
  have hCb : ∀ i, Bornology.IsBounded (C i) := by
    rintro (T | T)
    · exact isBounded_atom A (fun i => (hA i).2.1) T
    · exact isBounded_atom B (fun i => (hB i).2.1) T
  have hCd : Pairwise (Function.onFun Disjoint C) := by
    rintro (T | T) (T' | T') hne
    · exact pairwise_disjoint_atom A (fun e => hne (congrArg _ e))
    · exact Set.disjoint_left.2 fun z h1 h2 => hBsub T' h2 (hAsub T h1)
    · exact Set.disjoint_left.2 fun z h1 h2 => hBsub T h1 (hAsub T' h2)
    · exact pairwise_disjoint_atom B (fun e => hne (congrArg _ e))
  set X : Ω → {T : Finset (Fin k) // T.Nonempty} → ℕ := fun a T => (ω a ∩ atom A T).ncard with hX
  set Y : Ω → {T : Finset (Fin l) // T.Nonempty} → ℕ := fun a T => (ω a ∩ atom B T).ncard with hY
  have hXm : Measurable X := Measurable.of_eval fun T =>
    h.measurable_count _ (hCm (.inl T)) (hCb (.inl T))
  have hYm : Measurable Y := Measurable.of_eval fun T =>
    h.measurable_count _ (hCm (.inr T)) (hCb (.inr T))
  have hXY : IndepFun X Y P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hXm.aemeasurable hYm.aemeasurable]
    have hmp := measurePreserving_sumPiEquivProdPi
      (X := fun _ : {T : Finset (Fin k) // T.Nonempty} ⊕ {T : Finset (Fin l) // T.Nonempty} => ℕ)
      (fun i => poissonMeasure (volume (C i)).toReal.toNNReal)
    have hZm : Measurable fun a i => (ω a ∩ C i).ncard :=
      Measurable.of_eval fun i => h.measurable_count _ (hCm i) (hCb i)
    have e : (fun a => (X a, Y a)) = MeasurableEquiv.sumPiEquivProdPi (fun _ => ℕ)
        ∘ fun a i => (ω a ∩ C i).ncard := rfl
    rw [e, ← Measure.map_map (MeasurableEquiv.measurable _) hZm, h.map_counts C hCm hCb hCd,
      hmp.map_eq, h.map_counts (atom A) (fun T => hCm (.inl T)) (fun T => hCb (.inl T))
        (pairwise_disjoint_atom A),
      h.map_counts (atom B) (fun T => hCm (.inr T)) (fun T => hCb (.inr T))
        (pairwise_disjoint_atom B)]
    rfl
  set f : ({T : Finset (Fin k) // T.Nonempty} → ℕ) → Fin k → ℕ := fun n i =>
    ∑ T ∈ Finset.univ.filter (fun T : {T : Finset (Fin k) // T.Nonempty} => i ∈ T.1), n T with hf
  set g : ({T : Finset (Fin l) // T.Nonempty} → ℕ) → Fin l → ℕ := fun n i =>
    ∑ T ∈ Finset.univ.filter (fun T : {T : Finset (Fin l) // T.Nonempty} => i ∈ T.1), n T with hg
  have e1 : (fun a i => (ω a ∩ A i).ncard) = f ∘ X := by
    funext a i
    exact ncard_eq_sum_atom A (ω a) i (h.finite_inter a (hA i).2.1)
  have e2 : (fun a i => (ω a ∩ B i).ncard) = g ∘ Y := by
    funext a i
    exact ncard_eq_sum_atom B (ω a) i (h.finite_inter a (hB i).2.1)
  rw [e1, e2]
  exact hXY.comp (measurable_of_countable f) (measurable_of_countable g)

/-- **The points in a region and outside it are independent.** -/
theorem IsPoissonProcess.indepFun_counts [IsProbabilityMeasure P] (h : IsPoissonProcess P ω)
    (U : Set ℂ) :
    IndepFun (fun a (A : Inside U) => (ω a ∩ A.1).ncard)
      (fun a (B : Inside Uᶜ) => (ω a ∩ B.1).ncard) P := by
  refine IndepFun.process_indepFun_process
    (fun A => h.measurable_count _ A.2.1 A.2.2.1)
    (fun B => h.measurable_count _ B.2.1 B.2.2.1) fun I J => ?_
  have key := h.indepFun_fin U (fun i => (I.equivFin.symm i).1.1) (fun i => (J.equivFin.symm i).1.1)
    (fun i => (I.equivFin.symm i).1.2) (fun i => (J.equivFin.symm i).1.2)
  have e1 : (fun a (A : I) => (ω a ∩ A.1.1).ncard) = (fun (n : Fin I.card → ℕ) (A : I) =>
      n (I.equivFin A)) ∘ fun a i => (ω a ∩ (I.equivFin.symm i).1.1).ncard := by
    funext a A
    simp
  have e2 : (fun a (B : J) => (ω a ∩ B.1.1).ncard) = (fun (n : Fin J.card → ℕ) (B : J) =>
      n (J.equivFin B)) ∘ fun a i => (ω a ∩ (J.equivFin.symm i).1.1).ncard := by
    funext a B
    simp
  rw [e1, e2]
  exact key.comp (measurable_of_countable _) (measurable_of_countable _)

end ProximityRoutesKPZ
