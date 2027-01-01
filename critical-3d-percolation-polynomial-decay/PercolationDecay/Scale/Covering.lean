/-
Copyright (c) 2027 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Scales at which an increasing sequence is nearly linear with small slope

A monotone sequence whose total increase over `[0, J]` is small compared with
`J` has a point `m` in the middle third with `|f i - f m| ≤ ε |i - m|`.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace PercolationDecay

variable {f : ℕ → ℝ} {ε : ℝ} {J : ℕ}

theorem card_right_bad (hf : Monotone f) (hε : 0 < ε) (a : ℕ) (ha : a ≤ J) :
    (((Ico a (J + 1)).filter fun m => ∃ i, m < i ∧ i ≤ J ∧
      ε * (i - m) < f i - f m).card : ℝ) * ε ≤ f J - f a := by
  set P : ℕ → Prop := fun m => ∃ i, m < i ∧ i ≤ J ∧ ε * (i - m) < f i - f m with hP
  induction hn : J - a using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    by_cases haJ : a = J
    · have : (Ico a (J + 1)).filter P = ∅ := by
        refine filter_eq_empty_iff.2 fun m hm ⟨i, h1, h2, _⟩ => ?_
        rw [mem_Ico] at hm
        omega
      rw [this, haJ]
      simp
    have haJ' : a < J := lt_of_le_of_ne ha haJ
    by_cases hb : P a
    · obtain ⟨i, h1, h2, h3⟩ := hb
      have split : (Ico a (J + 1)).filter P ⊆ Ico a i ∪ (Ico i (J + 1)).filter P := by
        intro m hm
        rw [mem_filter, mem_Ico] at hm
        rw [mem_union, mem_Ico, mem_filter, mem_Ico]
        by_cases hmi : m < i
        · exact Or.inl ⟨hm.1.1, hmi⟩
        · exact Or.inr ⟨⟨not_lt.1 hmi, hm.1.2⟩, hm.2⟩
      have c := (card_le_card split).trans (card_union_le _ _)
      rw [Nat.card_Ico] at c
      have c' : (((Ico a (J + 1)).filter P).card : ℝ)
          ≤ ((i : ℝ) - a) + ((Ico i (J + 1)).filter P).card := by
        have := (Nat.cast_le (α := ℝ)).2 c
        rwa [Nat.cast_add, Nat.cast_sub h1.le] at this
      have r := ih (J - i) (by omega) i h2 rfl
      have := mul_le_mul_of_nonneg_right c' hε.le
      nlinarith
    · have : (Ico a (J + 1)).filter P = (Ico (a + 1) (J + 1)).filter P := by
        ext m
        simp only [mem_filter, mem_Ico]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨⟨lt_of_le_of_ne h1 (fun h => hb (h ▸ h3)), h2⟩, h3⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨⟨by omega, h2⟩, h3⟩
      rw [this]
      have r := ih (J - (a + 1)) (by omega) (a + 1) haJ' rfl
      have := hf (Nat.le_succ a)
      linarith

theorem card_left_bad (hf : Monotone f) (hε : 0 < ε) (b : ℕ) :
    (((range (b + 1)).filter fun m => ∃ i, i < m ∧
      ε * (m - i) < f m - f i).card : ℝ) * ε ≤ f b - f 0 := by
  set P : ℕ → Prop := fun m => ∃ i, i < m ∧ ε * (m - i) < f m - f i with hP
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    by_cases hb0 : b = 0
    · have : (range (b + 1)).filter P = ∅ := by
        refine filter_eq_empty_iff.2 fun m hm ⟨i, h1, _⟩ => ?_
        rw [mem_range] at hm
        omega
      rw [this, hb0]
      simp
    by_cases hb : P b
    · obtain ⟨i, h1, h3⟩ := hb
      have split : (range (b + 1)).filter P
          ⊆ Ico (i + 1) (b + 1) ∪ (range (i + 1)).filter P := by
        intro m hm
        rw [mem_filter, mem_range] at hm
        rw [mem_union, mem_Ico, mem_filter, mem_range]
        by_cases hmi : i + 1 ≤ m
        · exact Or.inl ⟨hmi, hm.1⟩
        · exact Or.inr ⟨by omega, hm.2⟩
      have c := (card_le_card split).trans (card_union_le _ _)
      rw [Nat.card_Ico, show b + 1 - (i + 1) = b - i by omega] at c
      have c' : (((range (b + 1)).filter P).card : ℝ)
          ≤ ((b : ℝ) - i) + ((range (i + 1)).filter P).card := by
        have := (Nat.cast_le (α := ℝ)).2 c
        rwa [Nat.cast_add, Nat.cast_sub h1.le] at this
      have r := ih i h1
      have := mul_le_mul_of_nonneg_right c' hε.le
      nlinarith
    · have : (range (b + 1)).filter P = (range (b - 1 + 1)).filter P := by
        ext m
        simp only [mem_filter, mem_range]
        constructor
        · rintro ⟨h1, h2⟩
          have : m ≠ b := fun h => hb (h ▸ h2)
          exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨by omega, h2⟩
      rw [this]
      have r := ih (b - 1) (by omega)
      have := hf (Nat.sub_le b 1)
      linarith

theorem good_scale (hf : Monotone f) (hε : 0 < ε) (h : 12 * (f J - f 0) < ε * (J - 3)) :
    ∃ m, J ≤ 3 * m ∧ 3 * m ≤ 2 * J ∧ ∀ i ≤ J, |f i - f m| ≤ ε * |(i : ℝ) - m| := by
  set R := (Ico 0 (J + 1)).filter fun m => ∃ i, m < i ∧ i ≤ J ∧
    ε * (i - m) < f i - f m with hR
  set L := (range (J + 1)).filter fun m => ∃ i, i < m ∧ ε * (m - i) < f m - f i with hL
  set M := Ico ((J + 2) / 3) (2 * J / 3 + 1) with hM
  have hbad : ¬ M ⊆ R ∪ L := by
    intro hsub
    have c := (card_le_card hsub).trans (card_union_le _ _)
    have r := card_right_bad hf hε 0 (Nat.zero_le J)
    have l := card_left_bad hf hε J
    rw [← hR] at r
    rw [← hL] at l
    have big : J ≤ 3 * M.card + 3 := by
      rw [hM, Nat.card_Ico]
      omega
    have big' : (J : ℝ) ≤ 3 * M.card + 3 := by exact_mod_cast big
    have c' : (M.card : ℝ) ≤ R.card + L.card := by exact_mod_cast c
    have := mul_le_mul_of_nonneg_right c' hε.le
    have := mul_le_mul_of_nonneg_left big' hε.le
    nlinarith
  obtain ⟨m, hm, hn⟩ := not_subset.1 hbad
  rw [hM, mem_Ico] at hm
  rw [mem_union, not_or] at hn
  have mJ : m ≤ J := by omega
  refine ⟨m, by omega, by omega, fun i hi => ?_⟩
  rcases lt_trichotomy i m with him | rfl | him
  · have : f m - f i ≤ ε * (m - i) := by
      by_contra c
      exact hn.2 (mem_filter.2 ⟨mem_range.2 (by omega), i, him, not_le.1 c⟩)
    have c : (i : ℝ) ≤ m := by exact_mod_cast him.le
    rw [abs_of_nonpos (sub_nonpos.2 (hf him.le)), abs_of_nonpos (sub_nonpos.2 c)]
    linarith
  · simp
  · have : f i - f m ≤ ε * (i - m) := by
      by_contra c
      exact hn.1 (mem_filter.2 ⟨mem_Ico.2 ⟨Nat.zero_le _, by omega⟩, i, him, hi,
        not_le.1 c⟩)
    have c : (m : ℝ) ≤ i := by exact_mod_cast him.le
    rw [abs_of_nonneg (sub_nonneg.2 (hf him.le)), abs_of_nonneg (sub_nonneg.2 c)]
    exact this

end PercolationDecay
