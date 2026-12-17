/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LightRoadNetworks.Report
/-!
# How much longer than the straight line a way is

Let `u` be a unit vector. A step `x • u + g` with `x > 0` is longer than its part in the direction `u` by at most
`‖g‖ ^ 2 / (2 * x)`. So a way from `a` to `b` that goes roughly in the direction of `b - a` is longer than `dist a b` by at
most the sum of these terms over its steps.
-/

@[expose] public section

namespace LightRoadNetworks

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

#report in /-- **One step.** -/
theorem norm_smul_add_le {u g : E} (hu : ‖u‖ = 1) {x : ℝ} (hx : 0 < x) :
    ‖x • u + g‖ ≤ inner ℝ u (x • u + g) + ‖g‖ ^ 2 / (2 * x) := by
  have h2x : 0 < 2 * x := by linarith
  have h1 := norm_add_sq_real (x • u) g
  rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hx.le, real_inner_smul_left] at h1
  have h2 : inner ℝ u (x • u + g) = x + inner ℝ u g := by
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
  have h3 : (‖x • u + g‖ - x) ^ 2 = 2 * x * (x + inner ℝ u g - ‖x • u + g‖) + ‖g‖ ^ 2 := by
    linear_combination h1
  have h4 : 0 ≤ (‖x • u + g‖ - x) ^ 2 / (2 * x) := div_nonneg (sq_nonneg _) h2x.le
  rw [h3, add_div, mul_div_cancel_left₀ _ h2x.ne'] at h4
  rw [h2]
  linarith

#report in /-- One step from `y` to `z`, if both points are known up to small errors: `y = a + s • u + g` and `z = a + t • u + g'`. -/
theorem dist_le_inner_add {u a y z g g' : E} (hu : ‖u‖ = 1) {s t ρ : ℝ} (hst : s < t) (hy : y = a + s • u + g)
    (hz : z = a + t • u + g') (hg : ‖g‖ ≤ ρ) (hg' : ‖g'‖ ≤ ρ) :
    dist y z ≤ inner ℝ u (z - y) + 2 * ρ ^ 2 / (t - s) := by
  have hx : 0 < t - s := sub_pos.2 hst
  have h1 : z - y = (t - s) • u + (g' - g) := by
    rw [hy, hz, sub_smul]
    abel
  have h2 : ‖g' - g‖ ≤ 2 * ρ := by
    refine (norm_sub_le _ _).trans ?_
    linarith
  have h3 : ‖g' - g‖ ^ 2 ≤ (2 * ρ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h4 : ‖g' - g‖ ^ 2 / (2 * (t - s)) ≤ 2 * ρ ^ 2 / (t - s) := by
    rw [div_le_div_iff₀ (by linarith) hx]
    have h5 := mul_le_mul_of_nonneg_right h3 hx.le
    linarith
  rw [dist_comm, dist_eq_norm, h1]
  exact (norm_smul_add_le hu hx).trans (by linarith)

#report in /-- The parts of the steps in the direction from `a` to `b` add up to `dist a b`. -/
theorem inner_direction {a b : E} (hab : a ≠ b) : inner ℝ ((dist a b)⁻¹ • (b - a)) (b - a) = dist a b := by
  have h : 0 < dist a b := dist_pos.2 hab
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, ← dist_eq_norm, dist_comm b a, pow_two, ← mul_assoc,
    inv_mul_cancel₀ h.ne', one_mul]

#report in theorem norm_direction {a b : E} (hab : a ≠ b) : ‖(dist a b)⁻¹ • (b - a)‖ = 1 := by
  have h : 0 < dist a b := dist_pos.2 hab
  rw [norm_smul, norm_inv, Real.norm_of_nonneg h.le, ← dist_eq_norm, dist_comm b a, inv_mul_cancel₀ h.ne']

end LightRoadNetworks
