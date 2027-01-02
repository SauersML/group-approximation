/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Chapter 3, §4: the iteration

A quantity which is at most half of its value at a larger scale, up to a constant, and which is
bounded at all, is at most that constant.
-/

@[expose] public section

set_option autoImplicit false

namespace ProximityRoutesKPZ
namespace Ch3

/-- The iteration of (4.1). -/
lemma iteration {j : ℕ → ℝ} {φ : ℕ → ℕ} {L₁ : ℕ} {A B : ℝ} (A0 : 0 ≤ A)
    (up : ∀ L, L₁ ≤ L → L₁ ≤ φ L) (step : ∀ L, L₁ ≤ L → j L ≤ A + j (φ L) / 2)
    (bound : ∀ L, j L ≤ B) : ∀ L, L₁ ≤ L → j L ≤ 2 * A := by
  have key : ∀ m : ℕ, ∀ L, L₁ ≤ L → j L ≤ 2 * A + B * (1 / 2) ^ m - 2 * A * (1 / 2) ^ m := by
    intro m
    induction m with
    | zero =>
      intro L _
      simpa using bound L
    | succ m ih =>
      intro L hL
      have a := step L hL
      have b := ih (φ L) (up L hL)
      rw [pow_succ]
      linarith
  intro L hL
  have t : Filter.Tendsto (fun m : ℕ => 2 * A + B * (1 / 2 : ℝ) ^ m - 2 * A * (1 / 2) ^ m)
      Filter.atTop (nhds (2 * A + B * 0 - 2 * A * 0)) := by
    have p : Filter.Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact (tendsto_const_nhds.add (p.const_mul B)).sub (p.const_mul (2 * A))
  rw [mul_zero, mul_zero, add_zero, sub_zero] at t
  exact ge_of_tendsto' t fun m => key m L hL

end Ch3
end ProximityRoutesKPZ
