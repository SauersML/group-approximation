/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The tail bound of the defects from a count

The last assumption of `Kinds.Good`, `∑ p a * exp (30 w a) ≤ 1/1000`, follows if there are at most
`exp (c n)` defects of size `n ≥ 1` and each has weight at most `exp (-b n)` with `b ≥ c + 38`
(estimate (9) of the dimension three paper, for large `β`).
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.Words

open Finset

/-- The geometric series from the first power. -/
theorem sum_pow_succ_le {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1 / 2) (N : ℕ) :
    ∑ n ∈ range N, r ^ (n + 1) ≤ 2 * r := by
  induction N with
  | zero => simpa using r0
  | succ N ih =>
    have e : ∑ n ∈ range (N + 1), r ^ (n + 1) = r * (∑ n ∈ range N, r ^ (n + 1)) + r := by
      rw [sum_range_succ', mul_sum, zero_add, pow_one]
      exact congrArg (· + r) (sum_congr rfl fun n _ ↦ pow_succ' r (n + 1))
    rw [e]
    have h₁ := mul_le_mul_of_nonneg_left ih r0
    have h₂ := mul_le_mul_of_nonneg_right r1 (show 0 ≤ 2 * r by linarith)
    linarith

/-- **The tail bound from a count.** -/
theorem sum_tail_le {A : Type*} [Fintype A] [DecidableEq A] (p : A → ℝ) (w : A → ℕ) {b c : ℝ}
    (w_pos : ∀ a, 1 ≤ w a) (hp : ∀ a, p a ≤ Real.exp (-b * w a))
    (hcount : ∀ n : ℕ, ((univ.filter fun a ↦ w a = n).card : ℝ) ≤ Real.exp (c * n))
    (hb : c + 38 ≤ b) : ∑ a, p a * Real.exp (30 * w a) ≤ 1 / 1000 := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.exp (-8) := ⟨_, rfl⟩
  have r0 : 0 ≤ r := hr ▸ (Real.exp_pos _).le
  have r1 : r ≤ 1 / 2000 := by
    have h₁ : (2.718 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9
      norm_num at this ⊢
      linarith
    have h₂ : (2000 : ℝ) ≤ Real.exp 8 := by
      have e : Real.exp 8 = Real.exp 1 ^ 8 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [e]
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h₁ 8)
    rw [hr, Real.exp_neg]
    refine (inv_anti₀ (by norm_num) h₂).trans ?_
    norm_num
  have maps : ∀ a ∈ (univ : Finset A), w a ∈ range (univ.sup w + 1) := by
    intro a ha
    have : w a ≤ univ.sup w := le_sup ha
    exact mem_range.2 (by omega)
  rw [← sum_fiberwise_of_maps_to maps]
  have each : ∀ n ∈ range (univ.sup w + 1),
      ∑ a ∈ univ.filter (fun a ↦ w a = n), p a * Real.exp (30 * w a) ≤
        if n = 0 then 0 else r ^ n := by
    intro n _
    split_ifs with h0
    · refine le_of_eq (sum_eq_zero fun a ha ↦ ?_)
      have h₁ := (mem_filter.1 ha).2
      have h₂ := w_pos a
      omega
    have term : ∀ a ∈ univ.filter (fun a ↦ w a = n),
        p a * Real.exp (30 * w a) ≤ Real.exp ((30 - b) * n) := by
      intro a ha
      rw [(mem_filter.1 ha).2]
      have h := hp a
      rw [(mem_filter.1 ha).2] at h
      refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans (le_of_eq ?_)
      rw [← Real.exp_add]
      exact congrArg _ (by ring)
    refine (sum_le_card_nsmul _ _ _ term).trans ?_
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (hcount n) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, hr, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_right hb n0
    linarith
  refine (sum_le_sum each).trans ?_
  rw [sum_range_succ', if_pos rfl, add_zero]
  simp only [Nat.add_one_ne_zero, if_false]
  refine (sum_pow_succ_le r0 (by linarith) _).trans ?_
  linarith

end ColdIsing.Words
