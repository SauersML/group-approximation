/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The interval lemma

Let `Φ` be a monotone real function of a set of natural numbers. Suppose that

* late numbers change `Φ` by as little as we like, and
* from some `k₀` on, a number `k` adds at most as much as all larger numbers together.

Then `Φ` takes every value between `Φ ∅` and `Φ {k₀, k₀ + 1, …}` (`exists_eq_of_exchange`).

For `Φ I = ∑ i ∈ I, a i` with positive numbers `a i` this is the classical fact on the sums of
subseries. The proof is the same: go through the numbers `k₀, k₀ + 1, …` one after the other, and take
`k` if the value stays at most `r`. The set of all numbers that are taken has the value `r`:

* the finite parts have a value at most `r`, and hence so has the whole set;
* suppose that the value is less than `r`. A late number that was left out could have been taken, so
  only finitely many are left out. The last of them could have been taken too, since it adds at most as
  much as all larger ones together. So none is left out, and the value is that of `{k₀, k₀ + 1, …}`.
-/

@[expose] public section

set_option autoImplicit false

namespace EverySpectralRadius

variable {Φ : Set ℕ → ℝ} {k₀ : ℕ} {r : ℝ}

open Classical in
/-- The numbers below `k` that are taken. -/
noncomputable def takenBelow (Φ : Set ℕ → ℝ) (k₀ : ℕ) (r : ℝ) : ℕ → Set ℕ
  | 0 => ∅
  | k + 1 => if k₀ ≤ k ∧ Φ (insert k (takenBelow Φ k₀ r k)) ≤ r then insert k (takenBelow Φ k₀ r k)
    else takenBelow Φ k₀ r k

/-- All numbers that are taken. -/
def taken (Φ : Set ℕ → ℝ) (k₀ : ℕ) (r : ℝ) : Set ℕ := {k | k ∈ takenBelow Φ k₀ r (k + 1)}

open Classical in
theorem takenBelow_succ (k : ℕ) : takenBelow Φ k₀ r (k + 1) =
    if k₀ ≤ k ∧ Φ (insert k (takenBelow Φ k₀ r k)) ≤ r then insert k (takenBelow Φ k₀ r k)
    else takenBelow Φ k₀ r k := rfl

theorem takenBelow_lt (k : ℕ) : ∀ i ∈ takenBelow Φ k₀ r k, i < k := by
  induction k with
  | zero => intro i hi; exact absurd hi (Set.notMem_empty i)
  | succ k ih =>
    intro i hi
    rw [takenBelow_succ] at hi
    split_ifs at hi
    · rcases Set.mem_insert_iff.1 hi with h | h
      · rw [h]; exact Nat.lt_succ_self k
      · exact (ih i h).trans (Nat.lt_succ_self k)
    · exact (ih i hi).trans (Nat.lt_succ_self k)

theorem takenBelow_le (h : Φ ∅ ≤ r) (k : ℕ) : Φ (takenBelow Φ k₀ r k) ≤ r := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [takenBelow_succ]
    split_ifs with h1
    · exact h1.2
    · exact ih

theorem mem_takenBelow_succ {i k : ℕ} (h : i < k) :
    i ∈ takenBelow Φ k₀ r (k + 1) ↔ i ∈ takenBelow Φ k₀ r k := by
  rw [takenBelow_succ]
  split_ifs
  · exact ⟨fun h1 => (Set.mem_insert_iff.1 h1).resolve_left h.ne, fun h1 => Set.mem_insert_of_mem k h1⟩
  · exact Iff.rfl

theorem mem_taken_iff {i k : ℕ} (h : i < k) : i ∈ taken Φ k₀ r ↔ i ∈ takenBelow Φ k₀ r k := by
  induction k with
  | zero => exact absurd h (Nat.not_lt_zero i)
  | succ k ih =>
    rcases (Nat.lt_succ_iff.1 h).lt_or_eq with h1 | h1
    · rw [mem_takenBelow_succ h1]; exact ih h1
    · rw [h1]; exact Iff.rfl

theorem takenBelow_subset (k : ℕ) : takenBelow Φ k₀ r k ⊆ taken Φ k₀ r := fun i hi =>
  (mem_taken_iff (takenBelow_lt k i hi)).2 hi

theorem mem_taken {k : ℕ} (hk : k₀ ≤ k) (h : Φ (insert k (takenBelow Φ k₀ r k)) ≤ r) :
    k ∈ taken Φ k₀ r := by
  show k ∈ takenBelow Φ k₀ r (k + 1)
  rw [takenBelow_succ, ite_eq_left ⟨hk, h⟩]
  exact Set.mem_insert k _

/-- **The interval lemma.** Let `Φ` be a monotone real function of a set of natural numbers. Suppose
that late numbers change it by as little as we like, and that every `k ≥ k₀` adds to a set of smaller
numbers at most as much as all larger numbers together. Then every `r` with
`Φ ∅ ≤ r < Φ {k₀, k₀ + 1, …}` is a value of `Φ`. -/
theorem exists_eq_of_exchange (hΦ : Monotone Φ)
    (hlate : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ I J : Set ℕ, (∀ j ∈ J, K ≤ j) → Φ (I ∪ J) ≤ Φ I + ε)
    (hex : ∀ k, k₀ ≤ k → ∀ I : Set ℕ, (∀ i ∈ I, i < k) → Φ (insert k I) ≤ Φ (I ∪ Set.Ioi k))
    (h0 : Φ ∅ ≤ r) (h1 : r < Φ (Set.Ici k₀)) : ∃ I : Set ℕ, Φ I = r := by
  refine ⟨taken Φ k₀ r, le_antisymm ?_ ?_⟩
  · refine le_of_forall_gt_imp_ge_of_dense fun q hq => ?_
    obtain ⟨K, hK⟩ := hlate (q - r) (sub_pos.2 hq)
    have h2 : taken Φ k₀ r ⊆ takenBelow Φ k₀ r K ∪ Set.Ici K := by
      intro k hk
      rcases lt_or_ge k K with h | h
      · exact Set.mem_union_left _ ((mem_taken_iff h).1 hk)
      · exact Set.mem_union_right _ (Set.mem_Ici.2 h)
    have h3 := hΦ h2
    have h4 := hK (takenBelow Φ k₀ r K) (Set.Ici K) fun j hj => Set.mem_Ici.1 hj
    have h5 := takenBelow_le (k₀ := k₀) h0 K
    linarith
  · by_contra! hlt
    have hout : ∀ k, k₀ ≤ k → k ∉ taken Φ k₀ r → r < Φ (insert k (takenBelow Φ k₀ r k)) := by
      intro k hk hk'
      by_contra! h
      exact hk' (mem_taken hk h)
    obtain ⟨K, hK⟩ := hlate (r - Φ (taken Φ k₀ r)) (sub_pos.2 hlt)
    obtain ⟨M, hKM, hkM⟩ : ∃ M, K ≤ M ∧ k₀ ≤ M := ⟨max K k₀, le_max_left _ _, le_max_right _ _⟩
    have hdown : ∀ n k, M ≤ k + n → k₀ ≤ k → k ∈ taken Φ k₀ r := by
      intro n
      induction n with
      | zero =>
        -- a late number that was left out could have been taken
        intro k hk hk0
        by_contra hk'
        have h2 := hout k hk0 hk'
        have h3 : Φ (insert k (takenBelow Φ k₀ r k)) ≤ Φ (insert k (taken Φ k₀ r)) :=
          hΦ (Set.insert_subset_insert (takenBelow_subset k))
        have h4 := hK (taken Φ k₀ r) {k} fun j hj => by
          rw [Set.mem_singleton_iff.1 hj]
          exact hKM.trans hk
        rw [Set.union_singleton] at h4
        linarith
      | succ n ih =>
        -- so could the last number that was left out
        intro k hk hk0
        by_contra hk'
        have h2 := hout k hk0 hk'
        have h3 := hex k hk0 (takenBelow Φ k₀ r k) (takenBelow_lt k)
        have h4 : Φ (takenBelow Φ k₀ r k ∪ Set.Ioi k) ≤ Φ (taken Φ k₀ r) :=
          hΦ (Set.union_subset (takenBelow_subset k) fun j hj => by
            have h5 : k < j := Set.mem_Ioi.1 hj
            exact ih j (by omega) (by omega))
        linarith
    have h5 : Φ (Set.Ici k₀) ≤ Φ (taken Φ k₀ r) :=
      hΦ fun k hk => hdown M k (Nat.le_add_left _ _) (Set.mem_Ici.1 hk)
    linarith

end EverySpectralRadius
