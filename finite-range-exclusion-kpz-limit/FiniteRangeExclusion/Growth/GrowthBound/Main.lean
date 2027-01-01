/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import FiniteRangeExclusion.Growth.GrowthBound.Second
public import FiniteRangeExclusion.Growth.Variance.Box
public import FiniteRangeExclusion.Growth.Variance.Statement

/-!
# The variance of the height at the origin when heights only rise

`growthBound` proves `Variance.GrowthBound`: for the totally asymmetric exclusion process in
equilibrium at density `1 / 2`, in every box that is large enough for the time `T ≥ 1`, the mean of
`(h_T(0) - T / 2) ^ 2` is at most `C * T ^ (2 / 3)`.

The bound is known: P. L. Ferrari and H. Spohn, arXiv:math-ph/0504041, found the limit law, and
M. Balázs, E. Cator and T. Seppäläinen, arXiv:math/0603306, proved the bound for last passage
percolation with couplings.  The proof here uses neither.  Its parts are: exact exponential moments
for starts with two slopes (`Moments.lean`), the lower tail from the minimum of two starts
(`Cut.lean`), and the concavity of the mean height in the slope (`Concave.lean`).  They are put
together in `Second.lean`.

`growth_window` is the same statement for the window, with the size of the window made explicit by
three inequalities.
-/

@[expose] public section

set_option autoImplicit false

namespace FiniteRangeExclusion.Growth.Variance

open Rings

/-- In a window that is large enough for the time the ends do not matter. -/
theorem exists_large (T B : ℝ) (hT : 0 ≤ T) : ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ M : ℕ, N₀ ≤ M →
    B ≤ M ∧ 2 * M * err M T ≤ 1 ∧ Real.exp (T / 2) * err M T ≤ 1 := by
  have h1 := tendsto_self_mul_const_pow_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have h2 : (0 : ℝ) < 1 / (16 * Real.exp (5 * T)) := by positivity
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (h1.eventually_le_const h2)
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge B
  refine ⟨max 1 (max N₁ N₂), lt_max_of_lt_left Nat.one_pos, fun M hM ↦ ?_⟩
  have hM1 : 1 ≤ M := (le_max_left _ _).trans hM
  have hM2 : N₁ ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hM3 : N₂ ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  have hM1' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have h3 : (M : ℝ) * (1 / 2) ^ M ≤ 1 / (16 * Real.exp (5 * T)) := hN₁ M hM2
  rw [le_div_iff₀ (by positivity)] at h3
  have h4 : (0 : ℝ) ≤ (1 / 2) ^ M := by positivity
  have h5 : Real.exp (4 * T) ≤ Real.exp (5 * T) := Real.exp_le_exp.2 (by linarith)
  have h6 : Real.exp (T / 2) * Real.exp (4 * T) ≤ Real.exp (5 * T) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have h7 : 0 ≤ (M : ℝ) * (1 / 2) ^ M := by positivity
  have h8 := mul_le_mul_of_nonneg_right h5 h7
  have h9 := mul_le_mul_of_nonneg_right h6 h4
  have h10 : (1 / 2 : ℝ) ^ M * Real.exp (5 * T) ≤ M * (1 / 2) ^ M * Real.exp (5 * T) := by
    have h11 := mul_le_mul_of_nonneg_right hM1' (mul_nonneg h4 (Real.exp_pos (5 * T)).le)
    linarith
  refine ⟨hN₂.trans (by exact_mod_cast hM3), ?_, ?_⟩
  · have e : 2 * M * err M T = 16 * (Real.exp (4 * T) * (M * (1 / 2) ^ M)) := by
      unfold err
      ring
    rw [e]
    linarith
  · have e : Real.exp (T / 2) * err M T =
        8 * (Real.exp (T / 2) * Real.exp (4 * T) * (1 / 2) ^ M) := by
      unfold err
      ring
    rw [e]
    linarith

/-- **The second moment in a window that is large enough.**  Here `x` is the third root of the
time. -/
theorem growth_window {M : ℕ} (hM : 0 < M) {x : ℝ} (hx : 1 ≤ x) (h1 : 2 * x + x ^ 3 ≤ M)
    (h2 : 2 * M * err M (x ^ 3) ≤ 1) (h3 : Real.exp (x ^ 3 / 2) * err M (x ^ 3) ≤ 1) :
    riseMean M (1 / 2) (1 / 2) (opened (2 * M) (1 / 2) (1 / 2)) (x ^ 3)
      (fun u ↦ ((u : ℝ) - x ^ 3 / 2) ^ 2) ≤ (546 + 512 * Real.exp 4) * x ^ 2 := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hT : 0 ≤ x ^ 3 := by positivity
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < 2 * M := by linarith
  have hhalf : (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 := ⟨by norm_num, by norm_num⟩
  -- moving ends and resting ends
  have h4 := riseMean_opened_le (T := x ^ 3) hM hhalf hhalf hhalf hhalf hT (mild_sq (x ^ 3 / 2))
    ((mild_sq (x ^ 3 / 2)).mul_left 2) zero_le_two fun u v _ _ ↦ by
      have h5 := sq_nonneg (((v : ℝ) - x ^ 3 / 2) - ((u : ℝ) - v))
      have h6 : (((u - v) ^ 2 : ℤ) : ℝ) = ((u : ℝ) - v) ^ 2 := by
        rw [Int.cast_pow, Int.cast_sub]
      rw [h6]
      linarith
  rw [riseMean_mul_left M _ _ _ (x ^ 3) 2 fun u ↦ ((u : ℝ) - x ^ 3 / 2) ^ 2] at h4
  -- resting ends
  have ha : 1 / (2 * x) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]
    linarith
  have ha3 : (1 / (2 * x)) ^ 3 * x ^ 3 ≤ 1 := by
    have e : (1 / (2 * x)) ^ 3 * x ^ 3 = 1 / 8 := by
      rw [← mul_pow]
      have e' : 1 / (2 * x) * x = 1 / 2 := by
        rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff (by positivity) two_ne_zero]
        ring
      rw [e']
      norm_num
    rw [e]
    norm_num
  have haM : 1 / (2 * (M : ℝ)) ≤ 1 / (2 * x) / 2 := by
    rw [div_div, div_le_div_iff₀ hM0 (by positivity)]
    linarith
  have h5 := flat_le hM hT ha ha3 (by linarith) haM
  rw [stepUp_at_zero] at h5
  have h6 : (2 * Real.exp 4 + 2 * (Real.exp (x ^ 3 / 2) * err M (x ^ 3))) / (1 / (2 * x)) ^ 2 =
      (2 * Real.exp 4 + 2 * (Real.exp (x ^ 3 / 2) * err M (x ^ 3))) * (4 * x ^ 2) := by
    rw [div_pow, one_pow, div_div_eq_mul_div, div_one]
    ring
  have h7 : (2 * Real.exp 4 + 2 * (Real.exp (x ^ 3 / 2) * err M (x ^ 3))) * (4 * x ^ 2) ≤
      (2 * Real.exp 4 + 2) * (4 * x ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rw [h6] at h5
  have h8 : err M (x ^ 3) ≤ 1 := by
    have h9 := mul_le_mul_of_nonneg_right (Real.one_le_exp (by linarith : 0 ≤ x ^ 3 / 2))
      (err_nonneg M (x ^ 3))
    linarith
  have h9 : 1 ≤ x ^ 2 := one_le_pow₀ hx
  have h10 : (2 * Real.exp 4 + 2) * (4 * x ^ 2) = 8 * (Real.exp 4 * x ^ 2) + 8 * x ^ 2 := by ring
  rw [h10] at h7
  have h11 : (546 + 512 * Real.exp 4) * x ^ 2 = 546 * x ^ 2 + 512 * (Real.exp 4 * x ^ 2) := by ring
  rw [h11]
  linarith

/-- The second moment of the height in the box for `c = 0` is one of the window. -/
theorem spread_eq {N : ℕ} (hN : 0 < N) (m : ℕ) (T k : ℝ) : spread N m 0 T k =
    riseMean N (stepUp 0) (stepUp 0) (opened (2 * N) (stepUp (-0)) (stepUp 0)) T
      fun u ↦ ((u : ℝ) - k) ^ 2 :=
  box_mean hN m 0 0 0 0 T (mild_sq k)

/-- **The variance of the height at the origin is at most of the order `T ^ (2 / 3)`**, for the
exclusion process in which heights only rise. -/
theorem growthBound : GrowthBound := by
  refine ⟨546 + 512 * Real.exp 4, by positivity, fun T hT ↦ ?_⟩
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  obtain ⟨x, hx⟩ : ∃ x, x = T ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have hx1 : 1 ≤ x := by
    rw [hx]
    exact Real.one_le_rpow hT (by norm_num)
  have hx3 : x ^ 3 = T := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hT0]
    norm_num
  have hx2 : T ^ (2 / 3 : ℝ) = x ^ 2 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hT0]
    norm_num
  obtain ⟨N₀, h0, hN₀⟩ := exists_large T (2 * x + x ^ 3) hT0
  refine ⟨N₀, h0, fun N m hN ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN₀ N hN
  have hN0 : 0 < N := h0.trans_le hN
  rw [spread_eq hN0, neg_zero, stepUp_at_zero, hx2]
  subst hx3
  exact growth_window hN0 hx1 h1 h2 h3

end FiniteRangeExclusion.Growth.Variance
