/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Few times see much excess at some scale

A maximal inequality on the integers.  The times `u` for which some interval starting (or ending)
at `u` carries more than a `1/k` share of its length are at most `k` times the total
(DESIGN-P7 section 12).  Deep clear times avoid them, so a large set close to a deep time has few
relevant plaquettes whatever its size.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Finset

variable {f : ℤ → ℤ}

/-- **One-sided maximal inequality.** -/
theorem card_le_of_heavy (f0 : ∀ t, 0 ≤ f t) (k : ℕ) (B : Finset ℤ) (W : Finset ℤ)
    (heavy : ∀ u ∈ B, ∃ d : ℕ, (d : ℤ) < k * ∑ t ∈ Icc u (u + d), f t ∧ Icc u (u + d) ⊆ W) :
    (B.card : ℤ) ≤ k * ∑ t ∈ W, f t := by
  induction B using Finset.strongInduction generalizing W with
  | H B ih =>
    rcases B.eq_empty_or_nonempty with rfl | ne
    · simpa using mul_nonneg (Int.natCast_nonneg k) (sum_nonneg fun t _ ↦ f0 t)
    obtain ⟨u, hu, least⟩ : ∃ u ∈ B, ∀ v ∈ B, u ≤ v :=
      ⟨B.min' ne, B.min'_mem ne, fun v hv ↦ B.min'_le v hv⟩
    obtain ⟨d, many, sub⟩ := heavy u hu
    obtain ⟨R, hR⟩ : ∃ R, R = B.filter fun v ↦ u + d < v := ⟨_, rfl⟩
    have rB : R ⊂ B := by
      rw [hR]
      refine filter_ssubset.2 ⟨u, hu, ?_⟩
      omega
    have rest : (R.card : ℤ) ≤ k * ∑ t ∈ W \ Icc u (u + d), f t := by
      refine ih R rB _ fun v hv ↦ ?_
      rw [hR, mem_filter] at hv
      obtain ⟨e, many', sub'⟩ := heavy v hv.1
      refine ⟨e, many', fun t ht ↦ mem_sdiff.2 ⟨sub' ht, fun c ↦ ?_⟩⟩
      rw [Finset.mem_Icc] at ht c
      omega
    have near : B \ R ⊆ Icc u (u + d) := by
      intro v hv
      rw [mem_sdiff, hR, mem_filter, not_and] at hv
      have := hv.2 hv.1
      have := least v hv.1
      rw [Finset.mem_Icc]
      omega
    have count : ((B \ R).card : ℤ) ≤ d + 1 := by
      have := card_le_card near
      rw [Int.card_Icc] at this
      omega
    have split := card_sdiff_add_card_eq_card rB.subset
    have sums := sum_sdiff (f := f) sub
    rw [← sums, mul_add]
    omega

/-- The one-sided inequality for intervals ending at the time. -/
theorem card_le_of_heavy_left (f0 : ∀ t, 0 ≤ f t) (k : ℕ) (B : Finset ℤ) (W : Finset ℤ)
    (heavy : ∀ u ∈ B, ∃ d : ℕ, (d : ℤ) < k * ∑ t ∈ Icc (u - d) u, f t ∧ Icc (u - d) u ⊆ W) :
    (B.card : ℤ) ≤ k * ∑ t ∈ W, f t := by
  have flip : ∀ a b : ℤ, ∑ t ∈ Icc a b, f (-t) = ∑ t ∈ Icc (-b) (-a), f t := by
    intro a b
    refine sum_nbij' (fun t ↦ -t) (fun t ↦ -t) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      (fun t _ ↦ neg_neg t) (fun t _ ↦ neg_neg t) fun t _ ↦ rfl
    · rw [Finset.mem_Icc] at ht ⊢
      omega
    · rw [Finset.mem_Icc] at ht ⊢
      omega
  have inj : Set.InjOn (Neg.neg : ℤ → ℤ) ↑B := neg_injective.injOn
  have main := card_le_of_heavy (f := fun t ↦ f (-t)) (fun t ↦ f0 _) k (B.image Neg.neg)
    (W.image Neg.neg) fun u hu ↦ by
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hu
      obtain ⟨d, many, sub⟩ := heavy v hv
      refine ⟨d, ?_, fun t ht ↦ mem_image.2 ⟨-t, sub ?_, neg_neg t⟩⟩
      · have e1 : -(-v + (d : ℤ)) = v - d := by ring
        rwa [flip, e1, neg_neg]
      · rw [Finset.mem_Icc] at ht ⊢
        omega
  rw [card_image_of_injOn inj, sum_image neg_injective.injOn] at main
  simpa only [neg_neg] using main

/-- A time is light if no interval around it, of radius `d ≥ D`, carries `d` or more. -/
def Light (f : ℤ → ℤ) (D : ℕ) (u : ℤ) : Prop :=
  ∀ d : ℕ, D ≤ d → ∑ t ∈ Icc (u - d) (u + d), f t ≤ d

/-- **Few times are heavy**: at most `8` times the total, once `D ≥ 1`. -/
theorem card_not_light (f0 : ∀ t, 0 ≤ f t) (D : ℕ) (hD : 1 ≤ D) (B W : Finset ℤ)
    (heavy : ∀ u ∈ B, ¬Light f D u)
    (reach : ∀ u ∈ B, ∀ d : ℕ, (d : ℤ) < ∑ t ∈ Icc (u - d) (u + d), f t →
      Icc (u - d) (u + d) ⊆ W) :
    (B.card : ℤ) ≤ 8 * ∑ t ∈ W, f t := by
  have one : ∀ u ∈ B, (∃ d : ℕ, (d : ℤ) < (4 : ℕ) * ∑ t ∈ Icc u (u + d), f t ∧
      Icc u (u + d) ⊆ W) ∨ ∃ d : ℕ, (d : ℤ) < (4 : ℕ) * ∑ t ∈ Icc (u - d) u, f t ∧
      Icc (u - d) u ⊆ W := by
    intro u hu
    have h := heavy u hu
    unfold Light at h
    push Not at h
    obtain ⟨d, dD, big⟩ := h
    have sub := reach u hu d big
    have split : ∑ t ∈ Icc (u - d) (u + d), f t ≤
        ∑ t ∈ Icc u (u + d), f t + ∑ t ∈ Icc (u - d) u, f t := by
      have cover : Icc (u - d) (u + d) ⊆ Icc u (u + d) ∪ Icc (u - d) u := by
        intro t ht
        rw [mem_union, Finset.mem_Icc, Finset.mem_Icc]
        rw [Finset.mem_Icc] at ht
        omega
      refine (sum_le_sum_of_subset_of_nonneg cover fun t _ _ ↦ f0 t).trans ?_
      have := sum_union_inter (s₁ := Icc u (u + d)) (s₂ := Icc (u - d) u) (f := f)
      have := sum_nonneg (s := Icc u (u + d) ∩ Icc (u - d) u) fun t _ ↦ f0 t
      omega
    rcases le_or_gt (∑ t ∈ Icc (u - d) u, f t) (∑ t ∈ Icc u (u + d), f t) with c | c
    · refine Or.inl ⟨d, by omega, fun t ht ↦ sub ?_⟩
      rw [Finset.mem_Icc] at ht ⊢
      omega
    · refine Or.inr ⟨d, by omega, fun t ht ↦ sub ?_⟩
      rw [Finset.mem_Icc] at ht ⊢
      omega
  have right := card_le_of_heavy f0 4 (B.filter fun u ↦ ∃ d : ℕ,
    (d : ℤ) < (4 : ℕ) * ∑ t ∈ Icc u (u + d), f t ∧ Icc u (u + d) ⊆ W) W
    fun u hu ↦ (mem_filter.1 hu).2
  have left := card_le_of_heavy_left f0 4 (B.filter fun u ↦ ∃ d : ℕ,
    (d : ℤ) < (4 : ℕ) * ∑ t ∈ Icc (u - d) u, f t ∧ Icc (u - d) u ⊆ W) W
    fun u hu ↦ (mem_filter.1 hu).2
  have cover : B ⊆ (B.filter fun u ↦ ∃ d : ℕ,
        (d : ℤ) < (4 : ℕ) * ∑ t ∈ Icc u (u + d), f t ∧ Icc u (u + d) ⊆ W) ∪
      B.filter fun u ↦ ∃ d : ℕ,
        (d : ℤ) < (4 : ℕ) * ∑ t ∈ Icc (u - d) u, f t ∧ Icc (u - d) u ⊆ W := by
    intro u hu
    rw [mem_union, mem_filter, mem_filter]
    rcases one u hu with h | h
    exacts [Or.inl ⟨hu, h⟩, Or.inr ⟨hu, h⟩]
  have := (card_le_card cover).trans (card_union_le _ _)
  omega

end ColdIsing.Stepped
