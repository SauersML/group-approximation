/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Chains.Rips
public import RankOneMERigidity.Taut.Model.Geodesic
public import RankOneMERigidity.Taut.Model.Metric
public import RankOneMERigidity.Taut.Frame.IsomBoundary

/-!
# Hyperbolic space satisfies the four point inequality
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open scoped RealInnerProductSpace

namespace RankOneMERigidity.Lib.Taut

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  {n : ℕ}

/-- The quasi-metric inequality for `‖1 - ⟨x, z⟩‖` on the closed unit ball. -/
theorem norm_one_sub_hdot_le {x y z : V K n} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖1 - hdot x z‖ ≤ 4 * ‖1 - hdot x y‖ + 2 * ‖1 - hdot y z‖ := by
  set a := ‖1 - hdot x y‖ with ha
  set b := ‖1 - hdot y z‖ with hb
  have re_le : ∀ u v : V K n, 1 - ⟪u, v⟫ ≤ ‖1 - hdot u v‖ := by
    intro u v
    have h := abs_inner_one_le (1 - hdot u v)
    rw [inner_sub_right, inner_one_hdot, real_inner_self_eq_norm_sq, norm_one, one_pow] at h
    exact (le_abs_self _).trans h
  have sq_le : ∀ u v : V K n, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖u - v‖ ^ 2 ≤ 2 * ‖1 - hdot u v‖ := by
    intro u v hu hv
    have h1 := re_le u v
    rw [norm_sub_sq_real]
    nlinarith [norm_nonneg u, norm_nonneg v]
  have h1 := sq_le x y hx hy
  have h2 : ‖z - y‖ ^ 2 ≤ 2 * b := by
    rw [norm_sub_rev]
    exact sq_le y z hy hz
  have h3 : ‖x - y‖ * ‖z - y‖ ≤ a + b := by
    nlinarith [sq_nonneg (‖x - y‖ - ‖z - y‖)]
  have h4 : 1 - ‖y‖ ^ 2 ≤ 2 * a := by
    have h5 := re_le x y
    have h6 := real_inner_le_norm x y
    have h7 : ‖x‖ * ‖y‖ ≤ ‖y‖ := mul_le_of_le_one_left (norm_nonneg _) hx
    nlinarith [norm_nonneg y]
  have h8 : ‖hdot y y‖ = ‖y‖ ^ 2 := by
    rw [hdot_self, norm_smul, norm_one, mul_one, Real.norm_of_nonneg (sq_nonneg _)]
  have e : 1 - hdot x z = (1 - hdot x y) + (1 - hdot y z) - (1 - hdot y y) -
      hdot (x - y) (z - y) := by
    have h9 : hdot (x - y) (z - y) = hdot x z - hdot x y - hdot y z + hdot y y := by
      have l : ∀ u v w : V K n, hdot (u - v) w = hdot u w - hdot v w := by
        intro u v w
        have h := hdot_add_left (u - v) v w
        rw [sub_add_cancel] at h
        rw [h, add_sub_cancel_right]
      have r : ∀ u v w : V K n, hdot u (v - w) = hdot u v - hdot u w := by
        intro u v w
        have h := hdot_add_right u (v - w) w
        rw [sub_add_cancel] at h
        rw [h, add_sub_cancel_right]
      rw [l, r, r]
      abel
    rw [h9]
    abel
  have h10 : ‖1 - hdot y y‖ ≤ 2 * a := by
    have h11 : (1 : K) - hdot y y = (1 - ‖y‖ ^ 2) • (1 : K) := by
      rw [hdot_self, sub_smul, one_smul]
    have h12 : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
    rw [h11, norm_smul, norm_one, mul_one, Real.norm_of_nonneg h12]
    exact h4
  have h13 := norm_hdot_le (x - y) (z - y)
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have h14 := norm_sub_le ((1 - hdot x y) + (1 - hdot y z)) (1 - hdot y y)
  have h15 := norm_add_le (1 - hdot x y) (1 - hdot y z)
  linarith

theorem coshD_four_zero (u v w : Hyp K n) :
    coshD u w * coshD 0 v ≤ 6 * max (coshD u v * coshD 0 w) (coshD u 0 * coshD v w) := by
  have h := norm_one_sub_hdot_le u.norm_lt.le v.norm_lt.le w.norm_lt.le
  have hu := ch_pos u.norm_lt
  have hv := ch_pos v.norm_lt
  have hw := ch_pos w.norm_lt
  rw [coshD_comm u 0, coshD_zero_left, coshD_zero_left, coshD_zero_left, coshD, coshD, coshD]
  set a := ‖1 - hdot (u : V K n) v‖
  set b := ‖1 - hdot (v : V K n) w‖
  set p := ch (u : V K n)
  set q := ch (v : V K n)
  set r := ch (w : V K n)
  have e : max (a * (p * q) * r) (p * (b * (q * r))) = max a b * (p * q * r) := by
    rw [max_mul_of_nonneg a b (by positivity)]
    congr 1 <;> ring
  rw [e]
  have h1 : ‖1 - hdot (u : V K n) w‖ ≤ 6 * max a b := by
    have := le_max_left a b
    have := le_max_right a b
    linarith
  calc ‖1 - hdot (u : V K n) w‖ * (p * r) * q
      = ‖1 - hdot (u : V K n) w‖ * (p * q * r) := by ring
    _ ≤ 6 * max a b * (p * q * r) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 6 * (max a b * (p * q * r)) := by ring

theorem coshD_four (u v o w : Hyp K n) :
    coshD u w * coshD o v ≤ 6 * max (coshD u v * coshD o w) (coshD u o * coshD v w) := by
  have h := coshD_four_zero ((boost o)⁻¹ • u) ((boost o)⁻¹ • v) ((boost o)⁻¹ • w)
  have h0 : (0 : Hyp K n) = (boost o)⁻¹ • o := by
    rw [eq_inv_smul_iff, boost_smul_zero]
  rw [h0] at h
  simpa only [coshD_smul] using h

theorem exp_dist_bounds (x y : Hyp K n) :
    coshD x y ≤ Real.exp (dist x y) ∧ Real.exp (dist x y) ≤ 2 * coshD x y := by
  have h1 : Real.cosh (dist x y) = coshD x y := Hyp.cosh_dist_eq x y
  have h2 := dist_nonneg (x := x) (y := y)
  have h3 : Real.exp (-dist x y) ≤ Real.exp (dist x y) := Real.exp_le_exp.2 (by linarith)
  have h4 := Real.exp_pos (-dist x y)
  rw [← h1, Real.cosh_eq]
  constructor <;> linarith

/-- The four point inequality. -/
theorem dist_four (u v o w : Hyp K n) :
    dist u w + dist o v ≤ max (dist u v + dist o w) (dist u o + dist v w) + 4 := by
  have h := coshD_four u v o w
  have pos : ∀ x y : Hyp K n, 0 < coshD x y := fun x y =>
    lt_of_lt_of_le one_pos (one_le_coshD x y)
  set M := max (dist u v + dist o w) (dist u o + dist v w) with hM
  have h1 : max (coshD u v * coshD o w) (coshD u o * coshD v w) ≤ Real.exp M := by
    refine max_le ?_ ?_
    · refine le_trans (mul_le_mul (exp_dist_bounds u v).1 (exp_dist_bounds o w).1 (pos _ _).le
        (Real.exp_pos _).le) ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (le_max_left _ _)
    · refine le_trans (mul_le_mul (exp_dist_bounds u o).1 (exp_dist_bounds v w).1 (pos _ _).le
        (Real.exp_pos _).le) ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (le_max_right _ _)
  have h2 : Real.exp (dist u w + dist o v) ≤ 24 * Real.exp M := by
    rw [Real.exp_add]
    have h3 := mul_le_mul (exp_dist_bounds u w).2 (exp_dist_bounds o v).2 (Real.exp_pos _).le
      (mul_nonneg zero_le_two (pos u w).le)
    nlinarith [h, h1]
  have h4 : (24 : ℝ) ≤ Real.exp 4 := by
    have h5 : (2.7 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9
      linarith
    have h6 : Real.exp 4 = Real.exp 1 ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h6]
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) h5 4)
    norm_num
  have h7 : Real.exp (dist u w + dist o v) ≤ Real.exp (M + 4) := by
    refine h2.trans ?_
    rw [Real.exp_add M, mul_comm (Real.exp M)]
    exact mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
  exact Real.exp_le_exp.1 h7

/-- Hyperbolic space is geodesic towards a given point. -/
theorem exists_between (o v : Hyp K n) {r : ℝ} (hr : 0 ≤ r) (hrd : r ≤ dist o v)
    (ξ₀ : Bdry K n) : ∃ w : Hyp K n, dist v w = r ∧ dist o w = dist o v - r := by
  have : Nontrivial (V K n) := ⟨(ξ₀ : V K n), 0, fun h => by
    have h1 : ‖(ξ₀ : V K n)‖ = 1 := Bdry.norm_eq ξ₀
    rw [h, norm_zero] at h1
    exact zero_ne_one h1⟩
  obtain ⟨ξ, hξ⟩ := exists_geo ((boost o)⁻¹ • v)
  have iso : ∀ x y : Hyp K n, dist (boost o • x) (boost o • y) = dist x y := fun x y => by
    change hdist _ _ = hdist _ _
    exact hdist_smul _ _ _
  have h0 : boost o • (0 : Hyp K n) = o := boost_smul_zero o
  have hv : boost o • ((boost o)⁻¹ • v) = v := smul_inv_smul _ _
  have hD : dist (0 : Hyp K n) ((boost o)⁻¹ • v) = dist o v := by
    rw [← iso, h0, hv]
  rw [hD] at hξ
  refine ⟨boost o • geo ξ (dist o v - r), ?_, ?_⟩
  · have h1 : dist ((boost o)⁻¹ • v) (geo ξ (dist o v - r)) = r := by
      rw [← hξ, dist_geo, sub_sub_cancel, abs_of_nonneg hr]
    have e := iso ((boost o)⁻¹ • v) (geo ξ (dist o v - r))
    rw [hv] at e
    rw [e, h1]
  · have e := iso 0 (geo ξ (dist o v - r))
    rw [h0] at e
    rw [e, ← geo_zero ξ, dist_geo, zero_sub, abs_neg, abs_of_nonneg (by linarith)]

end RankOneMERigidity.Lib.Taut
