/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The kernel that counts leaves

`kern y = max 0 (exp (-y) - exp (-3))` decreases in `y`, it is at most `exp (-y)`, and it is 0 from
`y = 3` on. With it the leaves of a tree are counted: a leaf at height `h` counts `kern (h / r)`.
A leaf that is far away does not count at all, and all moments can be taken with `exp (-y)`.
-/

@[expose] public section

set_option autoImplicit false

namespace SlowWalksOnTriangulations.Power

open Real

/-- The kernel: `exp (-y)`, moved down so that it is 0 from `y = 3` on. -/
noncomputable def kern (y : ℝ) : ℝ := max 0 (exp (-y) - exp (-3))

theorem kern_nonneg (y : ℝ) : 0 ≤ kern y := le_max_left _ _

theorem kern_le_exp (y : ℝ) : kern y ≤ exp (-y) :=
  max_le (exp_pos _).le (by linarith [exp_pos (-3)])

theorem kern_anti {x y : ℝ} (h : x ≤ y) : kern y ≤ kern x :=
  max_le_max le_rfl (by linarith [exp_le_exp.2 (neg_le_neg h)])

theorem kern_eq_zero {y : ℝ} (h : 3 ≤ y) : kern y = 0 :=
  max_eq_left (by linarith [exp_le_exp.2 (neg_le_neg h)])

theorem exp_neg_sub_le {x y : ℝ} : exp (-x) - exp (-y) ≤ (y - x) * exp (-x) := by
  have h1 : exp (-y) = exp (-x) * exp (-(y - x)) := by
    rw [← exp_add]
    congr 1
    ring
  have h2 := add_one_le_exp (-(y - x))
  have h3 := mul_le_mul_of_nonneg_left h2 (exp_pos (-x)).le
  rw [h1]
  linarith

theorem kern_sub_le {x y : ℝ} (h : x ≤ y) : kern x - kern y ≤ (y - x) * exp (-x) := by
  have h1 : 0 ≤ (y - x) * exp (-x) := mul_nonneg (sub_nonneg.2 h) (exp_pos _).le
  have h2 : exp (-y) - exp (-3) ≤ kern y := le_max_right _ _
  have h3 := exp_neg_sub_le (x := x) (y := y)
  have h4 : kern x ≤ kern y + (y - x) * exp (-x) :=
    max_le (add_nonneg (kern_nonneg y) h1) (by linarith)
  linarith

theorem abs_kern_sub_le (x y : ℝ) :
    |kern x - kern y| ≤ |x - y| * (exp (-x) + exp (-y)) := by
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 (kern_anti h)), abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    have h1 := kern_sub_le h
    have h2 : 0 ≤ (y - x) * exp (-y) := mul_nonneg (sub_nonneg.2 h) (exp_pos _).le
    linarith
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (kern_anti h)), abs_of_nonneg (sub_nonneg.2 h)]
    have h1 := kern_sub_le h
    have h2 : 0 ≤ (x - y) * exp (-x) := mul_nonneg (sub_nonneg.2 h) (exp_pos _).le
    linarith

/-- A lower bound for the kernel by exponential functions. -/
theorem exp_sub_le_kern {y : ℝ} (hy : 0 ≤ y) :
    exp (-(2 * y)) - exp (-3) * exp (-y) ≤ kern y := by
  have h1 : exp (-(2 * y)) = exp (-y) * exp (-y) := by
    rw [← exp_add]
    congr 1
    ring
  have h2 : exp (-y) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have h3 := exp_pos (-y)
  rw [h1]
  rcases le_total (exp (-3)) (exp (-y)) with h | h
  · have h4 : exp (-y) - exp (-3) ≤ kern y := le_max_right _ _
    have h5 := mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h2)
    linarith
  · have h4 := mul_nonneg (sub_nonneg.2 h) h3.le
    linarith [kern_nonneg y]

end SlowWalksOnTriangulations.Power
