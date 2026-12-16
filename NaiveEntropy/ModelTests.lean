/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import NaiveEntropy.FairCoin
import NaiveEntropy.Solution

/-!
# Tests of the definitions

Each definition of the shared block is tried on objects where the answer is known: on one where a property holds or a
number is positive, and on one where it fails or the number is `0`. Nothing here is part of the compared statement.

The examples are the shift of the integers on the sequences `ℤ → Bool`, with the measure of independent fair coins
(`fair`) and with the measure of one constant sequence (`Measure.dirac tails`).
-/

set_option autoImplicit false

open MeasureTheory Filter

open scoped ENNReal

namespace NaiveEntropy

/-! ### Refinement -/

/-- The constant sequence `false` has the value `false` at every place. -/
example (W : Finset Z) : still ∈ refinement twoSets W fun _ => 0 :=
  mem_refinement.2 fun _ => (by decide : false = decide ((0 : Fin 2) = 1))

/-- It does not have the value `true` at the place `1`. -/
example : still ∉ refinement twoSets ({1} : Finset Z) fun _ => 1 := fun h => by
  have h1 : false = decide ((1 : Fin 2) = 1) := mem_refinement.1 h ⟨1, Finset.mem_singleton_self 1⟩
  exact absurd h1 (by decide)

/-! ### Partitions -/

/-- The sets given by the toss at one place are a partition. -/
example : IsMeasurablePartition tossPartition := isMeasurablePartition_toss

/-- The whole space, taken twice, is not a partition. -/
example : ¬IsMeasurablePartition fun _ : Bool => (Set.univ : Set Coins) := fun h => by
  have h1 : Disjoint (Set.univ : Set Coins) Set.univ := h.2.1 false true Bool.false_ne_true
  exact Set.disjoint_left.1 h1 (Set.mem_univ (α := Coins) fun _ => false) (Set.mem_univ _)

/-! ### Shannon entropy -/

/-- The partition into one set has entropy `0`. -/
example {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    shannonEntropy μ (fun _ : Unit => (Set.univ : Set X)) = 0 := by
  rw [shannonEntropy]
  refine tsum_eq_zero_iff.2 fun _ => ?_
  show ENNReal.ofReal (-(μ.real Set.univ * Real.log (μ.real Set.univ))) = 0
  rw [probReal_univ, Real.log_one, mul_zero, neg_zero, ENNReal.ofReal_zero]

/-- The toss of a fair coin has positive entropy. -/
example : 0 < shannonEntropy fair (refinement tossPartition ({1} : Finset Z)) := by
  have h : ((({1} : Finset Z).card : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨1, by simp⟩).ne'
  have h1 : ENNReal.ofReal (Real.log 2) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.log_pos one_lt_two)).ne'
  exact lt_of_lt_of_le (ENNReal.mul_pos h1 h) (le_shannonEntropy {1})

/-! ### Measure naive entropy -/

/-- It is positive for the shift with independent fair coins. -/
example : 0 < naiveEntropy Z fair :=
  lt_of_lt_of_le (ENNReal.ofReal_pos.2 (Real.log_pos one_lt_two)) log_two_le_naiveEntropy

/-- The constant sequence `false`, as a sequence of coin tosses. -/
def tails : Coins := fun _ => false

theorem smul_tails (g : Z) : g • tails = tails := rfl

instance : SMulInvariantMeasure Z Coins (Measure.dirac tails) where
  measure_preimage_smul g s hs := by
    have hm : MeasurableSet ((fun F : Coins => g • F) ⁻¹' s) := measurable_shift g hs
    by_cases h : tails ∈ s
    · have h' : tails ∈ (fun F : Coins => g • F) ⁻¹' s := h
      rw [Measure.dirac_apply_of_mem h, Measure.dirac_apply_of_mem h']
    · have h' : tails ∉ (fun F : Coins => g • F) ⁻¹' s := h
      rw [Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hm, Set.indicator_of_notMem h,
        Set.indicator_of_notMem h']

/-- It is `0` for the same shift with the measure of the constant sequence `false`. -/
example : naiveEntropy Z (Measure.dirac tails) = 0 := by
  have hm : MeasurableSet {F : Coins | (MulAction.stabilizer Z F : Set Z).Finite} := measurableSet_finite_stabilizer
  have h : tails ∉ {F : Coins | (MulAction.stabilizer Z F : Set Z).Finite} := fun h => by
    have h1 : (MulAction.stabilizer Z tails : Set Z).Finite := h
    exact Set.infinite_univ (α := Z) (h1.subset fun g _ => MulAction.mem_stabilizer_iff.2 (smul_tails g))
  have h2 : Measure.dirac tails {F : Coins | (MulAction.stabilizer Z F : Set Z).Finite} = 0 := by
    rw [Measure.dirac_apply' _ hm, Set.indicator_of_notMem h]
  exact naiveEntropy_eq_zero _ (measure_eq_zero_iff_ae_notMem.1 h2)

/-! ### Covers and topological naive entropy -/

/-- Both sets of the cover by the value at one place are needed. -/
example : coverNumber (refinement twoSets ({1} : Finset Z)) = 2 := by
  rw [coverNumber_refinement, Finset.card_singleton, pow_one]

/-- For a family that does not cover the space the number is `0`. This case does not occur in the definition of the
topological naive entropy, which speaks only of covers. -/
example : coverNumber (fun _ : Unit => (∅ : Set Seqs)) = 0 := by
  rw [coverNumber]
  refine Nat.sInf_eq_zero.2 (Or.inr (Set.eq_empty_of_forall_notMem fun n hn => ?_))
  obtain ⟨s, hs, _⟩ := hn
  have h : still ∈ ⋃ i ∈ s, (fun _ : Unit => (∅ : Set Seqs)) i := by
    rw [hs]
    exact Set.mem_univ still
  obtain ⟨_, _, h1⟩ := Set.mem_iUnion₂.1 h
  exact Set.notMem_empty still h1

/-- The topological naive entropy of the shift is positive. -/
example : 0 < topologicalNaiveEntropy Z Seqs := topologicalNaiveEntropy_pos

/-- On a space with one point it is `0`. -/
example (Γ X : Type) [Group Γ] [MulAction Γ X] [TopologicalSpace X] [Unique X] : topologicalNaiveEntropy Γ X = 0 := by
  rw [topologicalNaiveEntropy]
  refine le_antisymm (iSup_le fun n => iSup_le fun U => iSup_le fun _ => iSup_le fun hU => ?_) bot_le
  rw [topologicalNaiveEntropyOf]
  refine iInf_le_of_le {1} (iInf_le_of_le (Finset.singleton_nonempty 1) (le_of_eq ?_))
  have hc : coverNumber (refinement U ({1} : Finset Γ)) ≤ 1 := by
    have h1 : (default : X) ∈ ⋃ i, U i := by
      rw [hU]
      exact Set.mem_univ _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h1
    have h2 : ∀ x : X, x ∈ refinement U ({1} : Finset Γ) fun _ => i := by
      intro x w
      show (w : Γ) • x ∈ U i
      rw [Unique.eq_default ((w : Γ) • x)]
      exact hi
    rw [coverNumber]
    exact Nat.sInf_le ⟨{fun _ => i}, Set.eq_univ_of_forall fun x =>
      Set.mem_iUnion₂.2 ⟨fun _ => i, Finset.mem_singleton_self _, h2 x⟩, Finset.card_singleton _⟩
  have hl : Real.log (coverNumber (refinement U ({1} : Finset Γ)) : ℝ) ≤ 0 :=
    Real.log_nonpos (Nat.cast_nonneg _) (by exact_mod_cast hc)
  rw [ENNReal.ofReal_eq_zero.2 hl, ENNReal.zero_div]

/-! ### The two versions of the question -/

/-- The first holds, and its hypotheses can hold for an infinite group. -/
example : MeasureVersion ∧ ∃ (Γ X : Type) (_ : Group Γ) (_ : Countable Γ) (_ : Infinite Γ) (_ : MeasurableSpace X)
    (_ : StandardBorelSpace X) (_ : MulAction Γ X) (_ : MeasurableConstSMul Γ X) (μ : Measure X)
    (_ : IsProbabilityMeasure μ) (_ : ErgodicSMul Γ X μ), 0 < naiveEntropy Γ μ :=
  ⟨measureVersion, exists_ergodic_pos_naiveEntropy⟩

/-- The second fails. -/
example : ¬TopologicalVersion := not_topologicalVersion

end NaiveEntropy
