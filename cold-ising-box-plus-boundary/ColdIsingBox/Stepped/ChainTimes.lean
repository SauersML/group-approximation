/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.ChainDeco

/-!
# The clear times of a chain of blocks, and the excess between them
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset

variable {s : ℤ} {r N₀ : ℕ}

variable (room : 7 ≤ r) (load : 27 ≤ N₀) (big : 4 * Real.sqrt N₀ + 10 < r)
include room load big

theorem chain_clear_take (l : List (Block r N₀ s)) :
    ∀ (T Y : ℤ) (σ : ℤ → ℤ) (a : Cell 2 → Col), Front r N₀ s T Y σ a → ∀ i ≤ l.length,
      Clear r N₀ s (chain T Y a l) ∅ (T + chainTime (l.take i)) := by
  induction l with
  | nil =>
    intro T Y σ a h i _
    have e : T + chainTime (([] : List (Block r N₀ s)).take i) = T := by simp [chainTime]
    rw [e]
    exact h.clear
  | cons B l ih =>
    intro T Y σ a h i hi
    obtain ⟨σ', f⟩ := front_attach room load big h B
    cases i with
    | zero =>
      have e : T + chainTime ((B :: l).take 0) = T := by simp [chainTime]
      rw [e]
      exact (chain_clear room load big (B :: l) T Y σ a h T le_rfl).2 h.clear
    | succ i =>
      have e : T + chainTime ((B :: l).take (i + 1)) = T + B.n + chainTime (l.take i) := by
        rw [List.take_succ_cons, chainTime_cons, add_assoc]
      rw [e]
      exact ih _ _ _ _ f i (by simpa using hi)

theorem sum_texc_take (l : List (Block r N₀ s)) :
    ∀ (T Y : ℤ) (σ : ℤ → ℤ) (a : Cell 2 → Col), Front r N₀ s T Y σ a →
      ∀ (i : ℕ) (hi : i < l.length),
        ∑ t ∈ Ico (T + chainTime (l.take i)) (T + chainTime (l.take (i + 1))),
          texc s (chain T Y a l) t = (l[i]).exc := by
  induction l with
  | nil => intro T Y σ a _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | cons B l ih =>
    intro T Y σ a h i hi
    obtain ⟨σ', f⟩ := front_attach room load big h B
    cases i with
    | zero =>
      have e₀ : T + chainTime ((B :: l).take 0) = T := by simp [chainTime]
      have e₁ : T + chainTime ((B :: l).take (0 + 1)) = T + chainTime [B] := by
        simp [chainTime]
      have one := sum_texc_chain room load big [B] T Y σ a h
      have exc : chainExc [B] = B.exc := by simp [chainExc]
      rw [exc] at one
      rw [e₀, e₁, List.getElem_cons_zero, ← one]
      refine sum_congr rfl fun t ht ↦ ?_
      have t1 : t < T + B.n := by
        have : chainTime [B] = (B.n : ℤ) := by simp [chainTime]
        rw [mem_Ico] at ht
        omega
      exact texc_chain_lt room load big l _ _ _ _ f t t1
    | succ i =>
      have e : ∀ k, T + chainTime ((B :: l).take (k + 1)) = T + B.n + chainTime (l.take k) := by
        intro k
        rw [List.take_succ_cons, chainTime_cons, add_assoc]
      rw [e i, e (i + 1), List.getElem_cons_succ]
      exact ih _ _ _ _ f i (by simpa using hi)

end ColdIsing.Stepped
