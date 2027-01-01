/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Inequalities for `tanh` and `exp`

* `tanh_le_self`, `sub_cube_le_tanh`: `x - x ^ 3 ≤ tanh x ≤ x` for `x ≥ 0`.
* `quadratic_le_exp`: `1 + x + x ^ 2 / 4 ≤ exp x` for `x ≥ -2`.
* `exp_le_one_add`: `exp x ≤ 1 + 2 * x` for `0 ≤ x ≤ 1`.
* `exp_neg_int_le`: for integers `u, v ≥ 0` the numbers `exp (-(s * u))` and `exp (-(s * v))` differ
  by at most `(u - v) ^ 2`.
-/

@[expose] public section

set_option autoImplicit false

namespace FiniteRangeExclusion.Growth.Variance

theorem sinh_le_mul_cosh {x : ℝ} (hx : 0 ≤ x) : Real.sinh x ≤ x * Real.cosh x := by
  have hd : ∀ s : ℝ, HasDerivAt (fun y ↦ y * Real.cosh y - Real.sinh y) (s * Real.sinh s) s := by
    intro s
    refine (((hasDerivAt_id' s).mul (Real.hasDerivAt_cosh s)).sub
      (Real.hasDerivAt_sinh s)).congr_deriv ?_
    ring
  have h : MonotoneOn (fun y ↦ y * Real.cosh y - Real.sinh y) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ ↦ (hd s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hd s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    have hs0 : 0 ≤ s := Set.mem_Ici.1 (interior_subset hs)
    rw [(hd s).deriv]
    exact mul_nonneg hs0 (Real.sinh_nonneg_iff.2 hs0)
  have h1 : 0 * Real.cosh 0 - Real.sinh 0 ≤ x * Real.cosh x - Real.sinh x :=
    h (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  rw [Real.sinh_zero, zero_mul, sub_zero] at h1
  exact sub_nonneg.1 h1

theorem tanh_le_self {x : ℝ} (hx : 0 ≤ x) : Real.tanh x ≤ x := by
  rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos x)]
  exact sinh_le_mul_cosh hx

theorem sub_cube_le_tanh {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 ≤ Real.tanh x := by
  have h1 := sinh_le_mul_cosh hx
  have h2 := Real.one_le_cosh x
  have h3 := Real.self_le_sinh_iff.2 hx
  have h4 := Real.cosh_sq x
  have h5 := pow_le_pow_left₀ (Real.sinh_nonneg_iff.2 hx) h1 2
  rw [mul_pow] at h5
  have h6 : (1 - x ^ 2) * Real.cosh x ≤ 1 := by
    rcases le_total (1 - x ^ 2) 0 with h | h
    · exact (mul_nonpos_of_nonpos_of_nonneg h (Real.cosh_pos x).le).trans zero_le_one
    · have h7 : Real.cosh x ≤ Real.cosh x ^ 2 := by nlinarith
      have h8 := mul_le_mul_of_nonneg_left h7 h
      have h9 : (1 - x ^ 2) * Real.cosh x ^ 2 = Real.cosh x ^ 2 - x ^ 2 * Real.cosh x ^ 2 := by ring
      linarith
  rw [Real.tanh_eq_sinh_div_cosh, le_div_iff₀ (Real.cosh_pos x)]
  calc (x - x ^ 3) * Real.cosh x = x * ((1 - x ^ 2) * Real.cosh x) := by ring
    _ ≤ x * 1 := mul_le_mul_of_nonneg_left h6 hx
    _ = x := mul_one x
    _ ≤ Real.sinh x := h3

theorem quadratic_le_exp {x : ℝ} (hx : -2 ≤ x) : 1 + x + x ^ 2 / 4 ≤ Real.exp x := by
  have h1 := Real.add_one_le_exp (x / 2)
  have h2 : 0 ≤ x / 2 + 1 := by linarith
  have h3 := pow_le_pow_left₀ h2 h1 2
  have h4 : Real.exp (x / 2) ^ 2 = Real.exp x := by
    rw [sq, ← Real.exp_add, add_halves]
  have h5 : (x / 2 + 1) ^ 2 = 1 + x + x ^ 2 / 4 := by ring
  rw [h4, h5] at h3
  exact h3

theorem exp_le_one_add {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp x ≤ 1 + 2 * x := by
  have h2 : |x| = x := abs_of_nonneg h0
  have h3 := Real.abs_exp_sub_one_le (x := x) (by rw [h2]; exact h1)
  rw [h2] at h3
  have h4 := (abs_le.1 h3).2
  linarith

theorem exp_neg_int_le {s : ℝ} (hs : 0 ≤ s) {u v : ℤ} (hu : 0 ≤ u) :
    Real.exp (-(s * u)) ≤ Real.exp (-(s * v)) + (((u - v) ^ 2 : ℤ) : ℝ) := by
  have hu' : (0 : ℝ) ≤ u := Int.cast_nonneg hu
  rcases le_or_gt v u with h | h
  · have h1 : (v : ℝ) ≤ u := Int.cast_le.2 h
    have h2 : Real.exp (-(s * u)) ≤ Real.exp (-(s * v)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left h1 hs))
    have h3 : (0 : ℝ) ≤ (((u - v) ^ 2 : ℤ) : ℝ) := Int.cast_nonneg (sq_nonneg _)
    linarith
  · have h1 : Real.exp (-(s * u)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hs hu'))
    have h2 : (1 : ℤ) ≤ (u - v) ^ 2 := by nlinarith
    have h3 : (1 : ℝ) ≤ (((u - v) ^ 2 : ℤ) : ℝ) := by exact_mod_cast h2
    have h4 := Real.exp_pos (-(s * v))
    linarith

end FiniteRangeExclusion.Growth.Variance
