/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SoficSectionConjecture.Library.Sofic.Asymptotics

/-!
# Weighted selection
-/

@[expose] public section

namespace GroupApproximation

open scoped BigOperators

/-- The diagonal level associated with a doubly indexed error array. -/
noncomputable def diagonalLevel (e : ℕ → ℕ → ℝ) (n : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (fun k ↦ e n k < 1 / ((k : ℝ) + 1)) n

theorem diagonalLevel_diverges (e : ℕ → ℕ → ℝ)
    (he : ∀ k, Vanishing fun n ↦ e n k) :
    ∀ k : ℕ, ∃ N : ℕ, ∀ n, N ≤ n → k ≤ diagonalLevel e n := by
  classical
  intro k
  have htol : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  obtain ⟨N₁, hN₁⟩ := he k (1 / ((k : ℝ) + 1)) htol
  refine ⟨max k N₁, fun n hn ↦ ?_⟩
  have hkn : k ≤ n := (le_max_left k N₁).trans hn
  have hspec : e n k < 1 / ((k : ℝ) + 1) :=
    lt_of_abs_lt (hN₁ n ((le_max_right k N₁).trans hn))
  exact Nat.le_findGreatest hkn hspec

theorem diagonalLevel_error (e : ℕ → ℕ → ℝ) (hnonneg : ∀ n k, 0 ≤ e n k)
    (he : ∀ k, Vanishing fun n ↦ e n k) :
    Vanishing fun n ↦ e n (diagonalLevel e n) := by
  classical
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N₁, hN₁⟩ := diagonalLevel_diverges e he k
  -- the predicate holds at level `0` for large `n`, so `findGreatest` is
  -- attained and its defining inequality is available
  obtain ⟨N₂, hN₂⟩ := he 0 1 (by norm_num)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hk_le : k ≤ diagonalLevel e n := hN₁ n ((le_max_left N₁ N₂).trans hn)
  have hzero : e n 0 < 1 / ((0 : ℝ) + 1) := by
    have := lt_of_abs_lt (hN₂ n ((le_max_right N₁ N₂).trans hn))
    simpa using this
  have hattained :
      e n (diagonalLevel e n) < 1 / ((diagonalLevel e n : ℝ) + 1) := by
    have :=
      Nat.findGreatest_spec (P := fun k ↦ e n k < 1 / ((k : ℝ) + 1))
        (Nat.zero_le n) (by simpa using hzero)
    simpa [diagonalLevel] using this
  have hmono : 1 / ((diagonalLevel e n : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    have : (k : ℝ) ≤ (diagonalLevel e n : ℝ) := by exact_mod_cast hk_le
    linarith
  rw [abs_of_nonneg (hnonneg n _)]
  calc
    e n (diagonalLevel e n) < 1 / ((diagonalLevel e n : ℝ) + 1) := hattained
    _ ≤ 1 / ((k : ℝ) + 1) := hmono
    _ < ε := by simpa using hk

end GroupApproximation
