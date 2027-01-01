/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Chapter 2, §5: the geometry of Lemma 5.1

Nearly straight triples have nearly equal directions, and the errors at dyadic distances add up.
-/

@[expose] public section

set_option autoImplicit false

open Real Finset

namespace ProximityRoutesKPZ
namespace Ch2

/-- The unit vector in the direction of `a` (zero for `a = 0`). -/
noncomputable def udir (a : ℂ) : ℂ := (‖a‖⁻¹ : ℝ) • a

lemma norm_udir {a : ℂ} (ha : a ≠ 0) : ‖udir a‖ = 1 := by
  rw [udir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 ha)]

lemma norm_smul_udir (a : ℂ) : ‖a‖ • udir a = a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [udir]
  · rw [udir, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 ha), one_smul]

/-- The squared distance of two directions. -/
lemma sq_norm_udir_sub {a v : ℂ} (ha : a ≠ 0) (hv : ‖v‖ = 1) :
    ‖udir a - v‖ ^ 2 = 2 * (‖a‖ - inner ℝ a v) / ‖a‖ := by
  have h0 : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  have hi : inner ℝ (udir a) v = ‖a‖⁻¹ * inner ℝ a v := by
    rw [udir, real_inner_smul_left]
  rw [norm_sub_sq_real, norm_udir ha, hv, hi]
  field_simp
  ring

/-- If `0, a, b` is nearly a straight line in this order, `a` and `b` have nearly the same
direction. -/
lemma sq_norm_udir_le {a b : ℂ} {e : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ‖a‖ + ‖b - a‖ ≤ ‖b‖ + e) : ‖udir a - udir b‖ ^ 2 ≤ 2 * e / ‖a‖ := by
  rw [sq_norm_udir_sub ha (norm_udir hb)]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  have h1 : inner ℝ (b - a) (udir b) ≤ ‖b - a‖ := by
    have := real_inner_le_norm (b - a) (udir b)
    rwa [norm_udir hb, mul_one] at this
  have h2 : inner ℝ b (udir b) = ‖b‖ := by
    have h0 : ‖b‖ ≠ 0 := norm_ne_zero_iff.2 hb
    rw [udir, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  rw [inner_sub_left, h2] at h1
  linarith

/-- The same with the errors of the shape lemma: an error `C d^(24/25)` at distance `≥ d` turns
the direction by at most `√(2C) d^(-1/50)`. -/
lemma norm_udir_le_rpow {a b : ℂ} {C d : ℝ} (hC : 0 ≤ C) (hd : 0 < d) (ha : d ≤ ‖a‖)
    (hb : b ≠ 0) (h : ‖a‖ + ‖b - a‖ ≤ ‖b‖ + C * d ^ (24 / 25 : ℝ)) :
    ‖udir a - udir b‖ ≤ √(2 * C) * d ^ (-(1 / 50) : ℝ) := by
  have ha0 : a ≠ 0 := norm_pos_iff.1 (hd.trans_le ha)
  have hr : 0 ≤ √(2 * C) * d ^ (-(1 / 50) : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) (rpow_nonneg hd.le _)
  refine (sq_le_sq₀ (norm_nonneg _) hr).1 ?_
  refine (sq_norm_udir_le ha0 hb h).trans ?_
  have e : (√(2 * C) * d ^ (-(1 / 50) : ℝ)) ^ 2 = 2 * (C * d ^ (24 / 25 : ℝ)) / d := by
    have e1 : (d ^ (-(1 / 50) : ℝ)) ^ 2 = d ^ (24 / 25 : ℝ) / d := by
      rw [← rpow_natCast (d ^ (-(1 / 50) : ℝ)) 2, ← rpow_mul hd.le]
      nth_rewrite 3 [← rpow_one d]
      rw [← rpow_sub hd]
      norm_num
    rw [mul_pow, Real.sq_sqrt (by positivity), e1]
    ring
  rw [e]
  exact div_le_div_of_nonneg_left
    (mul_nonneg zero_le_two (mul_nonneg hC (rpow_nonneg hd.le _))) hd ha

/-- **Stable directions.** Points `x_0, ..., x_N` at dyadically growing distances from `z`, each
consecutive pair nearly on a straight line from `z`: every direction is close to the last one. -/
lemma stable_directions {z : ℂ} {x : ℕ → ℂ} {N : ℕ} {C d : ℝ} (hC : 0 ≤ C) (hd : 0 < d)
    (hfar : ∀ k ≤ N, d * 2 ^ k ≤ ‖x k - z‖)
    (hstr : ∀ k < N, ‖x k - z‖ + ‖x (k + 1) - x k‖
      ≤ ‖x (k + 1) - z‖ + C * (d * 2 ^ k) ^ (24 / 25 : ℝ))
    {i : ℕ} (hi : i ≤ N) :
    ‖udir (x i - z) - udir (x N - z)‖
      ≤ √(2 * C) * d ^ (-(1 / 50) : ℝ) / (1 - 2 ^ (-(1 / 50) : ℝ)) := by
  set ρ : ℝ := 2 ^ (-(1 / 50) : ℝ) with hρ
  have hρ0 : 0 ≤ ρ := rpow_nonneg zero_le_two _
  have hρ1 : ρ < 1 := rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  set A : ℝ := √(2 * C) * d ^ (-(1 / 50) : ℝ) with hA
  have hA0 : 0 ≤ A := mul_nonneg (Real.sqrt_nonneg _) (rpow_nonneg hd.le _)
  have step : ∀ k < N, dist (udir (x k - z)) (udir (x (k + 1) - z)) ≤ A * ρ ^ k := by
    intro k hk
    have hdk : 0 < d * 2 ^ k := mul_pos hd (pow_pos two_pos _)
    have hb : x (k + 1) - z ≠ 0 :=
      norm_pos_iff.1 ((mul_pos hd (pow_pos two_pos _)).trans_le (hfar (k + 1) hk))
    have h := norm_udir_le_rpow (a := x k - z) (b := x (k + 1) - z) hC hdk (hfar k hk.le) hb
      (by rw [sub_sub_sub_cancel_right]; exact hstr k hk)
    rw [dist_eq_norm]
    refine h.trans (le_of_eq ?_)
    have e : (d * 2 ^ k) ^ (-(1 / 50) : ℝ) = d ^ (-(1 / 50) : ℝ) * ρ ^ k := by
      rw [mul_rpow hd.le (pow_nonneg zero_le_two _), hρ, ← rpow_natCast (2 : ℝ) k,
        ← rpow_mul zero_le_two, mul_comm (k : ℝ), rpow_mul_natCast zero_le_two]
    rw [e, hA, mul_assoc]
  have h := dist_le_Ico_sum_of_dist_le (f := fun k => udir (x k - z)) (d := fun k => A * ρ ^ k)
    hi (fun _ hk => step _ hk)
  rw [dist_eq_norm] at h
  refine h.trans ?_
  have hs : ∑ k ∈ Ico i N, ρ ^ k ≤ 1 / (1 - ρ) := by
    refine (sum_le_sum_of_subset_of_nonneg (t := range N) (fun k hk => ?_)
      (fun k _ _ => pow_nonneg hρ0 k)).trans ?_
    · exact mem_range.2 (mem_Ico.1 hk).2
    rw [geom_sum_eq hρ1.ne, show (ρ ^ N - 1) / (ρ - 1) = (1 - ρ ^ N) / (1 - ρ) by
      rw [← neg_div_neg_eq, neg_sub, neg_sub]]
    exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hρ0 N)) (sub_nonneg.2 hρ1.le)
  rw [← mul_sum, div_eq_mul_one_div A]
  exact mul_le_mul_of_nonneg_left hs hA0

/-- **The direction of the end.** A segment which crosses the strip of width `n` and is not much
longer than `n` is nearly horizontal. -/
lemma sq_norm_udir_sub_one_le {w : ℂ} {n e : ℝ} (hn : 0 < n) (hw : w.re = n) (he : ‖w‖ ≤ n + e) :
    ‖udir w - 1‖ ^ 2 ≤ 2 * e / n := by
  have hnw : n ≤ ‖w‖ := hw ▸ Complex.re_le_norm w
  have hw0 : w ≠ 0 := norm_pos_iff.1 (hn.trans_le hnw)
  have hi : inner ℝ w (1 : ℂ) = n := by
    rw [Complex.inner]
    simp [hw]
  rw [sq_norm_udir_sub hw0 norm_one, hi]
  have he0 : 0 ≤ e := by linarith
  exact (div_le_div_of_nonneg_right (by linarith) (norm_nonneg _)).trans
    (div_le_div_of_nonneg_left (mul_nonneg zero_le_two he0) hn hnw)

/-- **Item 2 of Lemma 5.1.** A far point `x`, seen from `z` near `o` in a nearly horizontal
direction, lies in the cone `(x - o).re ≥ |x - o| / 2`. -/
lemma half_le_re_of_udir {o z x : ℂ} (hz : 8 * ‖z - o‖ ≤ ‖x - o‖) (hx : x ≠ o)
    (hu : ‖udir (x - z) - 1‖ ≤ 1 / 4) : ‖x - o‖ / 2 ≤ (x - o).re := by
  have hr : 0 < ‖x - o‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  have e : x - o = (x - z) + (z - o) := by ring
  have h1 : ‖x - o‖ ≤ ‖x - z‖ + ‖z - o‖ := by
    rw [e]; exact norm_add_le _ _
  have h2 : 3 / 4 ≤ (udir (x - z)).re := by
    have := (Complex.abs_re_le_norm (udir (x - z) - 1)).trans hu
    rw [Complex.sub_re, Complex.one_re, abs_le] at this
    linarith [this.1]
  have h3 : 3 / 4 * ‖x - z‖ ≤ (x - z).re := by
    have h4 := congrArg Complex.re (norm_smul_udir (x - z))
    rw [Complex.smul_re, smul_eq_mul] at h4
    rw [← h4, mul_comm]
    exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  have h5 : -‖z - o‖ ≤ (z - o).re := (abs_le.1 (Complex.abs_re_le_norm _)).1
  rw [e, Complex.add_re, ← e]
  linarith

end Ch2
end ProximityRoutesKPZ
