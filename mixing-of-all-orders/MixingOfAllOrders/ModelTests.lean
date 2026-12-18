/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import MixingOfAllOrders.CompactForm
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Tests of the definitions

Each definition is tried on an action where the answer is known, one where it holds and one where
it fails. In all of them nothing moves: every time is the identity. If the space has one point, the
action is mixing of all orders. If the space is a fair coin and the group isn't compact, the action
isn't mixing, and it isn't mixing of all orders, since the coin shows the same side at all times.
Nothing here is part of the compared statements.
-/

set_option autoImplicit false

open MeasureTheory Filter
open scoped Topology

namespace MixingOfAllOrders

/-- The action in which every time is the identity. -/
@[reducible] def trivialAction (G Ω : Type*) [Group G] : MulAction G Ω where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

attribute [local instance] trivialAction

variable {G Ω : Type*} [Group G]

lemma preimage_trivial (g : G) (A : Set Ω) : (fun x : Ω => g • x) ⁻¹' A = A :=
  Set.ext fun _ => Iff.rfl

variable [TopologicalSpace G] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- One point: the action is continuous and mixing. -/
example [Subsingleton Ω] : IsContinuousMixing G μ where
  measurePreserving _ := MeasurePreserving.id μ
  continuous A _ := by
    simp only [preimage_trivial, Set.inter_self]
    exact tendsto_const_nhds
  mixing A B _ _ := by
    simp only [preimage_trivial]
    have h : μ (A ∩ B) = μ A * μ B := by
      rcases A.eq_empty_or_nonempty with hA | hA
      · rw [hA, Set.empty_inter, measure_empty, zero_mul]
      · rw [Subsingleton.eq_univ_of_nonempty hA, Set.univ_inter, measure_univ, one_mul]
    rw [h]
    exact tendsto_const_nhds

/-- One point: the action is mixing of all orders. -/
example [Subsingleton Ω] : IsMixingOfAllOrders G μ := by
  intro k A _ ε hε
  refine ⟨∅, isCompact_empty, fun g _ => ?_⟩
  simp only [preimage_trivial]
  have h : μ.real (⋂ i, A i) = ∏ i, μ.real (A i) := by
    by_cases hne : ∀ i, (A i).Nonempty
    · have h1 : ∀ i, A i = Set.univ := fun i => Subsingleton.eq_univ_of_nonempty (hne i)
      simp only [h1, Set.iInter_univ, probReal_univ, Finset.prod_const_one]
    · obtain ⟨i, hi⟩ := not_forall.1 hne
      have h1 : A i = ∅ := Set.not_nonempty_iff_eq_empty.1 hi
      have h2 : (⋂ j, A j) = ∅ := Set.eq_empty_of_forall_notMem fun x hx => by
        have h3 : x ∈ A i := Set.mem_iInter.1 hx i
        rw [h1] at h3
        exact Set.notMem_empty x h3
      have h3 : μ.real (A i) = 0 := by rw [h1, measureReal_empty]
      rw [h2, measureReal_empty]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) h3).symm
  rw [h, sub_self, abs_zero]
  exact hε

/-- An event of probability `1/2` that never changes isn't independent of itself. -/
lemma not_isContinuousMixing [NoncompactSpace G] {A : Set Ω} (hA : MeasurableSet A)
    (h : μ.real A = 1 / 2) : ¬ IsContinuousMixing G μ := by
  intro hmix
  have h1 := hmix.mixing A A hA hA
  simp only [preimage_trivial, Set.inter_self] at h1
  have h2 : μ A * μ A = μ A := tendsto_nhds_unique h1 tendsto_const_nhds
  have h3 := congrArg ENNReal.toReal h2
  rw [ENNReal.toReal_mul] at h3
  change μ.real A * μ.real A = μ.real A at h3
  rw [h] at h3
  norm_num at h3

/-- The same for mixing of all orders, with two events and the times `g` and `1`. -/
lemma not_isMixingOfAllOrders [IsTopologicalGroup G] [NoncompactSpace G] {A : Set Ω}
    (hA : MeasurableSet A) (h : μ.real A = 1 / 2) : ¬ IsMixingOfAllOrders G μ := by
  intro hall
  obtain ⟨K, hK, hg⟩ := hall 2 (fun _ => A) (fun _ => hA) (1 / 4) (by norm_num)
  have hK' : IsCompact (K ∪ (fun x : G => x⁻¹) '' K) := hK.union (hK.image continuous_inv)
  obtain ⟨g, hgK⟩ := (Set.ne_univ_iff_exists_notMem _).1 hK'.ne_univ
  have hfar : ∀ i j : Fin 2, i ≠ j →
      (![g, 1] : Fin 2 → G) i * ((![g, 1] : Fin 2 → G) j)⁻¹ ∉ K := by
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun h => (h rfl).elim, fun _ hmem => ?_⟩,
      Fin.forall_fin_two.2 ⟨fun _ hmem => ?_, fun h => (h rfl).elim⟩⟩
    · have h1 : g * (1 : G)⁻¹ ∈ K := hmem
      rw [inv_one, mul_one] at h1
      exact hgK (Set.mem_union_left _ h1)
    · have h1 : 1 * g⁻¹ ∈ K := hmem
      rw [one_mul] at h1
      exact hgK (Set.mem_union_right _ ⟨g⁻¹, h1, inv_inv g⟩)
  have h2 : |μ.real (⋂ i, (fun x : Ω => (![g, 1] : Fin 2 → G) i • x) ⁻¹' A) -
      ∏ _i : Fin 2, μ.real A| < 1 / 4 := hg ![g, 1] hfar
  simp only [preimage_trivial, Set.iInter_const] at h2
  rw [Fin.prod_univ_two, h, show (1 / 2 : ℝ) - 1 / 2 * (1 / 2) = 1 / 4 by norm_num,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at h2
  exact lt_irrefl _ h2

/-- A fair coin. -/
noncomputable def coin : Measure Bool :=
  (2⁻¹ : ENNReal) • Measure.dirac true + (2⁻¹ : ENNReal) • Measure.dirac false

instance : IsProbabilityMeasure coin := ⟨by simp [coin, ENNReal.inv_two_add_inv_two]⟩

lemma coin_true : coin.real {true} = 1 / 2 := by
  simp [coin, Measure.real]

/-- A coin that never changes: the action isn't mixing. -/
example [NoncompactSpace G] : ¬ IsContinuousMixing G coin :=
  not_isContinuousMixing (measurableSet_singleton true) coin_true

/-- A coin that never changes: the action isn't mixing of all orders. -/
example [IsTopologicalGroup G] [NoncompactSpace G] : ¬ IsMixingOfAllOrders G coin :=
  not_isMixingOfAllOrders (measurableSet_singleton true) coin_true

/-- The assumption of `commutative_group` fails for the integers: the trivial subgroup is open and
compact. -/
example : ¬ ∀ H : Subgroup (Multiplicative ℤ),
    IsOpen (H : Set (Multiplicative ℤ)) → ¬ IsCompact (H : Set (Multiplicative ℤ)) := by
  intro h
  refine h ⊥ (isOpen_discrete _) ?_
  rw [Subgroup.coe_bot]
  exact isCompact_singleton

end MixingOfAllOrders
