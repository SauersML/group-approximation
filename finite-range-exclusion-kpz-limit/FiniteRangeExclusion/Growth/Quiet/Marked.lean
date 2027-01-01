/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Quiet.Words

/-!
# Few rings, and sets of clocks that all ring

* `ringProb_length_le`: Markov's inequality for the number of rings.
* `ringProb_all_le`: if finitely many disjoint sets of clocks ring on average at most `ε` times each,
  then all of them ring with probability at most `ε ^ n`, where `n` is the number of the sets.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal NNReal

namespace FiniteRangeExclusion.Growth.Quiet

universe u

variable {I : Type u} [Fintype I]

/-! ## Indicators and probabilities -/

open Classical in
/-- One if `P` holds, and zero otherwise. -/
noncomputable def ind (P : Prop) : ℝ≥0∞ :=
  if P then 1 else 0

theorem ind_pos {P : Prop} (h : P) : ind P = 1 :=
  if_pos h

theorem ind_neg {P : Prop} (h : ¬ P) : ind P = 0 :=
  if_neg h

theorem ind_mono {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by
  by_cases hP : P
  · rw [ind_pos hP, ind_pos (h hP)]
  · rw [ind_neg hP]
    exact zero_le

theorem ind_le_one (P : Prop) : ind P ≤ 1 := by
  by_cases hP : P
  · exact (ind_pos hP).le
  · rw [ind_neg hP]
    exact zero_le

theorem ringProb_eq (ρ : I → ℝ≥0) (E : List I → Prop) :
    ringProb ρ E = ringMean ρ fun w ↦ ind (E w) :=
  rfl

theorem ringProb_mono {ρ : I → ℝ≥0} {E E' : List I → Prop} (h : ∀ w, E w → E' w) :
    ringProb ρ E ≤ ringProb ρ E' := by
  rw [ringProb_eq, ringProb_eq]
  exact ringMean_mono fun w ↦ ind_mono (h w)

theorem ringProb_le_one (ρ : I → ℝ≥0) (E : List I → Prop) : ringProb ρ E ≤ 1 := by
  rw [ringProb_eq]
  exact (ringMean_mono fun w ↦ ind_le_one (E w)).trans (ringMean_one ρ).le

/-- The probability that a clock rings at all. -/
theorem ringProb_ne_nil (ρ : I → ℝ≥0) :
    ringProb ρ (fun w ↦ w ≠ []) ≤ ((∑ i, ρ i : ℝ≥0) : ℝ≥0∞) := by
  rw [ringProb_eq, ← ringMean_length]
  refine ringMean_mono fun w ↦ ?_
  by_cases hw : w ≠ []
  · rw [ind_pos hw]
    exact_mod_cast List.length_pos_iff.2 hw
  · rw [ind_neg hw]
    exact zero_le

/-- Markov's inequality for the number of rings. -/
theorem ringProb_length_le (ρ : I → ℝ≥0) (K : ℕ) :
    ringProb ρ (fun w ↦ K < w.length) ≤
      (((∑ i, ρ i) / ((K + 1 : ℕ) : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
  have h0 : ((K + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero K)
  have ht : ((K + 1 : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  rw [ENNReal.coe_div (Nat.cast_ne_zero.2 (Nat.succ_ne_zero K)), ENNReal.coe_natCast,
    ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl ht), ringProb_eq, ← ringMean_mul_right,
    ← ringMean_length]
  refine ringMean_mono fun w ↦ ?_
  by_cases hw : K < w.length
  · rw [ind_pos hw, one_mul]
    exact Nat.cast_le.2 hw
  · rw [ind_neg hw, zero_mul]
    exact zero_le

/-! ## Restricted rates -/

omit [Fintype I] in
theorem onlyRate_pos {p : I → Prop} [DecidablePred p] (ρ : I → ℝ≥0) {i : I} (h : p i) :
    onlyRate p ρ i = ρ i :=
  if_pos h

omit [Fintype I] in
theorem onlyRate_neg {p : I → Prop} [DecidablePred p] (ρ : I → ℝ≥0) {i : I} (h : ¬ p i) :
    onlyRate p ρ i = 0 :=
  if_neg h

omit [Fintype I] in
theorem onlyRate_le (p : I → Prop) [DecidablePred p] (ρ : I → ℝ≥0) (i : I) :
    onlyRate p ρ i ≤ ρ i := by
  by_cases h : p i
  · exact (onlyRate_pos ρ h).le
  · rw [onlyRate_neg ρ h]
    exact zero_le

/-- A property that only looks at the clocks with the property `p`. -/
theorem ringProb_filter (ρ : I → ℝ≥0) (p : I → Prop) [DecidablePred p] (E : List I → Prop) :
    ringProb ρ (fun w ↦ E (w.filter fun i ↦ p i)) = ringProb (onlyRate p ρ) E := by
  rw [ringProb_eq, ringProb_eq, splitting ρ p fun u _ ↦ ind (E u)]
  exact ringMean_congr fun u ↦ ringMean_const _ _

/-! ## Several sets of clocks -/

/-- Disjoint sets of clocks ring independently: all of them ring with probability at most `ε ^ n`. -/
theorem ringProb_all_le {J : Type*} (s : Finset J) (A : J → I → Prop) (ρ : I → ℝ≥0) (ε : ℝ≥0)
    (hA : ∀ j ∈ s, ∀ j' ∈ s, j ≠ j' → ∀ i, A j i → ¬ A j' i)
    (hε : ∀ j ∈ s, ∑ i, (open Classical in onlyRate (A j) ρ i) ≤ ε) :
    ringProb ρ (fun w ↦ ∀ j ∈ s, ∃ i ∈ w, A j i) ≤ (ε : ℝ≥0∞) ^ s.card := by
  classical
  induction s using Finset.induction_on generalizing ρ with
  | empty =>
    rw [Finset.card_empty, pow_zero]
    exact ringProb_le_one _ _
  | insert j s hj ih =>
    have hjs : j ∈ insert j s := Finset.mem_insert_self j s
    have hsub : ∀ {j'}, j' ∈ s → j' ∈ insert j s := fun h ↦ Finset.mem_insert_of_mem h
    have h1 : ringProb (onlyRate (A j) ρ) (fun u ↦ ∃ i ∈ u, A j i) ≤ (ε : ℝ≥0∞) := by
      refine (ringProb_mono fun u hu ↦ ?_).trans
        ((ringProb_ne_nil _).trans (ENNReal.coe_le_coe.2 (hε j hjs)))
      obtain ⟨i, hi, -⟩ := hu
      exact List.ne_nil_of_mem hi
    have h2 : ringProb (onlyRate (fun i ↦ ¬ A j i) ρ) (fun v ↦ ∀ j' ∈ s, ∃ i ∈ v, A j' i) ≤
        (ε : ℝ≥0∞) ^ s.card := by
      refine ih _ (fun a ha b hb ↦ hA a (hsub ha) b (hsub hb)) fun a ha ↦ ?_
      refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) (hε a (hsub ha))
      by_cases h : A a i
      · rw [onlyRate_pos _ h, onlyRate_pos _ h]
        exact onlyRate_le _ _ _
      · rw [onlyRate_neg _ h]
        exact zero_le
    have key : ringProb ρ (fun w ↦ ∀ j' ∈ insert j s, ∃ i ∈ w, A j' i) =
        ringMean (onlyRate (A j) ρ) fun u ↦ ringMean (onlyRate (fun i ↦ ¬ A j i) ρ) fun v ↦
          ind (∃ i ∈ u, A j i) * ind (∀ j' ∈ s, ∃ i ∈ v, A j' i) := by
      rw [← splitting ρ (A j) fun u v ↦
        ind (∃ i ∈ u, A j i) * ind (∀ j' ∈ s, ∃ i ∈ v, A j' i), ringProb_eq]
      refine ringMean_congr fun w ↦ ?_
      by_cases hw : ∀ j' ∈ insert j s, ∃ i ∈ w, A j' i
      · have e1 : ∃ i ∈ w.filter fun i ↦ A j i, A j i := by
          obtain ⟨i, hi, h⟩ := hw j hjs
          exact ⟨i, List.mem_filter.2 ⟨hi, decide_eq_true h⟩, h⟩
        have e2 : ∀ j' ∈ s, ∃ i ∈ w.filter fun i ↦ ¬ A j i, A j' i := by
          intro j' hj'
          obtain ⟨i, hi, h⟩ := hw j' (hsub hj')
          have hne : j' ≠ j := fun e ↦ hj (e ▸ hj')
          exact ⟨i, List.mem_filter.2
            ⟨hi, decide_eq_true (hA j' (hsub hj') j hjs hne i h)⟩, h⟩
        rw [ind_pos hw, ind_pos e1, ind_pos e2, one_mul]
      · rw [ind_neg hw]
        by_cases e1 : ∃ i ∈ w.filter fun i ↦ A j i, A j i
        · have e2 : ¬ ∀ j' ∈ s, ∃ i ∈ w.filter fun i ↦ ¬ A j i, A j' i := by
            intro h
            refine hw fun j' hj' ↦ ?_
            rcases Finset.mem_insert.1 hj' with e | hs
            · obtain ⟨i, hi, h'⟩ := e1
              exact ⟨i, (List.mem_filter.1 hi).1, e ▸ h'⟩
            · obtain ⟨i, hi, h'⟩ := h j' hs
              exact ⟨i, (List.mem_filter.1 hi).1, h'⟩
          rw [ind_neg e2, mul_zero]
        · rw [ind_neg e1, zero_mul]
    rw [key]
    calc ringMean (onlyRate (A j) ρ) (fun u ↦ ringMean (onlyRate (fun i ↦ ¬ A j i) ρ) fun v ↦
            ind (∃ i ∈ u, A j i) * ind (∀ j' ∈ s, ∃ i ∈ v, A j' i))
        = ringMean (onlyRate (A j) ρ) fun u ↦ ind (∃ i ∈ u, A j i) *
            ringProb (onlyRate (fun i ↦ ¬ A j i) ρ) fun v ↦ ∀ j' ∈ s, ∃ i ∈ v, A j' i :=
          ringMean_congr fun u ↦ ringMean_mul_left _ _ _
      _ = ringProb (onlyRate (A j) ρ) (fun u ↦ ∃ i ∈ u, A j i) *
            ringProb (onlyRate (fun i ↦ ¬ A j i) ρ) fun v ↦ ∀ j' ∈ s, ∃ i ∈ v, A j' i :=
          ringMean_mul_right _ _ _
      _ ≤ (ε : ℝ≥0∞) * (ε : ℝ≥0∞) ^ s.card := mul_le_mul' h1 h2
      _ = (ε : ℝ≥0∞) ^ (insert j s).card := by
          rw [Finset.card_insert_of_notMem hj, pow_succ']

end FiniteRangeExclusion.Growth.Quiet
