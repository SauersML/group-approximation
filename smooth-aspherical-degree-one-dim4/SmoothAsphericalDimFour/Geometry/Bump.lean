/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The bump function `psi`, and the one point of a ray where the bumps add up to `1`

`bump ρ q` is the value of `ψ` at `r` with `q = r²`: it is smooth in `q`, is `1` at `0`, vanishes from
`ρ²` on and decreases strictly between.  `existsUnique_level` is the first part of `lem:graph`: on a
ray on which all the `|c u + m e|` grow, the sum of the `τ u` is `1` at exactly one point.
-/

@[expose] public section

open Set
open scoped BigOperators ContDiff

noncomputable section

namespace SmoothAsphericalDimFour.Geometry

theorem expNegInvGlue_strictMonoOn : StrictMonoOn expNegInvGlue (Ici 0) := by
  intro x (hx : 0 ≤ x) y _ hxy
  have hy : 0 < y := hx.trans_lt hxy
  rcases hx.eq_or_lt with h | h
  · rw [← h, expNegInvGlue.zero]
    exact expNegInvGlue.pos_of_pos hy
  · simp only [expNegInvGlue, if_neg (not_le.2 h), if_neg (not_le.2 hy)]
    exact Real.exp_lt_exp.2 (neg_lt_neg (by
      simpa using inv_strictAnti₀ h hxy))

theorem smoothTransition_strictMonoOn : StrictMonoOn Real.smoothTransition (Icc 0 1) := by
  rintro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ hxy
  have a : expNegInvGlue x < expNegInvGlue y := expNegInvGlue_strictMonoOn hx0 hy0 hxy
  have b : expNegInvGlue (1 - y) < expNegInvGlue (1 - x) :=
    expNegInvGlue_strictMonoOn (show (0 : ℝ) ≤ 1 - y by linarith)
      (show (0 : ℝ) ≤ 1 - x by linarith) (by linarith)
  have b1 : 0 < expNegInvGlue (1 - x) := expNegInvGlue.pos_of_pos (by linarith)
  have a0 := expNegInvGlue.nonneg x
  unfold Real.smoothTransition
  rw [div_lt_div_iff₀ (Real.smoothTransition.pos_denom x) (Real.smoothTransition.pos_denom y)]
  nlinarith [mul_le_mul_of_nonneg_left b.le a0, mul_lt_mul_of_pos_right a b1]

/-- `ψ(r)` for `q = r²`. -/
def bump (ρ q : ℝ) : ℝ := Real.smoothTransition (1 - q / ρ ^ 2)

theorem contDiff_bump (ρ : ℝ) : ContDiff ℝ ∞ (bump ρ) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const _))

theorem bump_nonneg (ρ q : ℝ) : 0 ≤ bump ρ q := Real.smoothTransition.nonneg _

theorem bump_zero (ρ : ℝ) : bump ρ 0 = 1 := by
  rw [bump, zero_div, sub_zero, Real.smoothTransition.one]

theorem bump_eq_zero {ρ q : ℝ} (hρ : 0 < ρ) (h : ρ ^ 2 ≤ q) : bump ρ q = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : 1 ≤ q / ρ ^ 2 := (one_le_div (by positivity)).2 h
  linarith

theorem bump_anti {ρ q q' : ℝ} (h : q ≤ q') : bump ρ q' ≤ bump ρ q :=
  Real.smoothTransition.monotone
    (sub_le_sub_left (div_le_div_of_nonneg_right h (sq_nonneg ρ)) _)

theorem bump_strict {ρ q q' : ℝ} (hρ : 0 < ρ) (h0 : 0 ≤ q) (h : q < q') (h1 : q < ρ ^ 2) :
    bump ρ q' < bump ρ q := by
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hq : q / ρ ^ 2 < 1 := (div_lt_one hρ2).2 h1
  have hq0 : 0 ≤ q / ρ ^ 2 := div_nonneg h0 hρ2.le
  by_cases h' : q' < ρ ^ 2
  · have hq' : q' / ρ ^ 2 < 1 := (div_lt_one hρ2).2 h'
    have hlt : q / ρ ^ 2 < q' / ρ ^ 2 := div_lt_div_of_pos_right h hρ2
    refine smoothTransition_strictMonoOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith)
  · rw [bump_eq_zero hρ (not_lt.1 h')]
    exact Real.smoothTransition.pos_of_pos (by linarith)

/-- `|c + m e|²` for a unit vector `e` with `b = Re (c ē)`. -/
def rayNorm (a b m : ℝ) : ℝ := a + 2 * m * b + m ^ 2

variable {U : Type*} [Fintype U]

/-- The sum of the `τ u` at the point of the ray with parameter `m`. -/
def raySum (ρ : ℝ) (a b : U → ℝ) (m : ℝ) : ℝ := ∑ u, 2 * bump ρ (rayNorm (a u) (b u) m)

theorem continuous_raySum (ρ : ℝ) (a b : U → ℝ) : Continuous (raySum ρ a b) := by
  unfold raySum rayNorm
  have := (contDiff_bump ρ).continuous
  fun_prop

/-- **On the ray the sum of the `τ u` is `1` at exactly one point, and that point is near.** -/
theorem existsUnique_level {ρ : ℝ} (hρ : 0 < ρ) (a b : U → ℝ) (ha : ∀ u, 0 ≤ a u)
    (hb : ∀ u, 0 ≤ b u) (v : U) (hav : a v = 0) (hbv : b v = 0) :
    (∃! m, 0 ≤ m ∧ raySum ρ a b m = 1) ∧ ∀ m, 0 ≤ m → raySum ρ a b m = 1 → 0 < m ∧ m < ρ := by
  have far : ∀ m, ρ ≤ m → raySum ρ a b m = 0 := by
    intro m hm
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [bump_eq_zero hρ, mul_zero]
    have h1 : ρ ^ 2 ≤ m ^ 2 := by nlinarith
    have h2 : 0 ≤ 2 * m * b u := by
      have := hb u
      have : 0 ≤ m := hρ.le.trans hm
      positivity
    unfold rayNorm
    linarith [ha u]
  have at0 : 2 ≤ raySum ρ a b 0 := by
    have h : 2 * bump ρ (rayNorm (a v) (b v) 0) = 2 := by
      have e : rayNorm (a v) (b v) 0 = 0 := by simp [rayNorm, hav]
      rw [e, bump_zero, mul_one]
    exact h.symm.le.trans (Finset.single_le_sum (f := fun u => 2 * bump ρ (rayNorm (a u) (b u) 0))
      (fun u _ => mul_nonneg zero_le_two (bump_nonneg _ _)) (Finset.mem_univ v))
  have near : ∀ m, 0 ≤ m → raySum ρ a b m = 1 → 0 < m ∧ m < ρ := by
    intro m hm h
    refine ⟨hm.lt_of_ne fun e => ?_, lt_of_not_ge fun h' => ?_⟩
    · rw [← e] at h
      linarith
    · rw [far m h'] at h
      exact zero_ne_one h
  have strict : ∀ m m', 0 ≤ m → m < m' → m < ρ → raySum ρ a b m' < raySum ρ a b m := by
    intro m m' hm hmm hmρ
    have hle : ∀ u, rayNorm (a u) (b u) m ≤ rayNorm (a u) (b u) m' := by
      intro u
      unfold rayNorm
      have := mul_le_mul_of_nonneg_right hmm.le (hb u)
      have : m ^ 2 ≤ m' ^ 2 := by nlinarith
      linarith
    refine Finset.sum_lt_sum (fun u _ => mul_le_mul_of_nonneg_left (bump_anti (hle u)) zero_le_two)
      ⟨v, Finset.mem_univ v, mul_lt_mul_of_pos_left ?_ two_pos⟩
    have e : ∀ x, rayNorm (a v) (b v) x = x ^ 2 := fun x => by simp [rayNorm, hav, hbv]
    rw [e, e]
    exact bump_strict hρ (sq_nonneg m) (by nlinarith) (by nlinarith)
  refine ⟨?_, near⟩
  obtain ⟨m, hm, h⟩ : (1 : ℝ) ∈ raySum ρ a b '' Icc 0 ρ := by
    refine intermediate_value_Icc' hρ.le (continuous_raySum ρ a b).continuousOn ?_
    rw [far ρ le_rfl]
    exact ⟨zero_le_one, by linarith⟩
  refine ⟨m, ⟨hm.1, h⟩, ?_⟩
  rintro m' ⟨hm', h'⟩
  rcases lt_trichotomy m m' with hl | hl | hl
  · have := strict m m' hm.1 hl (near m hm.1 h).2
    rw [h, h'] at this
    exact absurd this (lt_irrefl _)
  · exact hl.symm
  · have := strict m' m hm' hl (near m' hm' h').2
    rw [h, h'] at this
    exact absurd this (lt_irrefl _)

/-- The derivative of the transition function is positive inside. -/
theorem exists_deriv_smoothTransition {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    ∃ d > 0, HasDerivAt Real.smoothTransition d x := by
  have key : ∀ y : ℝ, 0 < y → ∃ d > 0, HasDerivAt expNegInvGlue d y := by
    intro y hy
    refine ⟨Real.exp (-y⁻¹) * (y ^ 2)⁻¹, mul_pos (Real.exp_pos _) (by positivity), ?_⟩
    have h : HasDerivAt (fun y : ℝ => Real.exp (-y⁻¹)) (Real.exp (-y⁻¹) * (y ^ 2)⁻¹) y := by
      have := ((hasDerivAt_inv hy.ne').neg).exp
      simpa using this
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hy] with z hz
    simp [expNegInvGlue, not_le.2 hz]
  obtain ⟨a, ha, Ha⟩ := key x h0
  obtain ⟨b, hb, Hb⟩ := key (1 - x) (by linarith)
  have Hb' : HasDerivAt (fun y => expNegInvGlue (1 - y)) (-b) x := by
    exact HasDerivAt.comp_const_sub 1 x Hb
  have fx := expNegInvGlue.pos_of_pos h0
  have fy := expNegInvGlue.pos_of_pos (show 0 < 1 - x by linarith)
  have hden : expNegInvGlue x + expNegInvGlue (1 - x) ≠ 0 := (add_pos fx fy).ne'
  have H : HasDerivAt (fun y => expNegInvGlue y / (expNegInvGlue y + expNegInvGlue (1 - y)))
      ((a * (expNegInvGlue x + expNegInvGlue (1 - x)) - expNegInvGlue x * (a + -b)) /
        (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2) x := Ha.div (Ha.add Hb') hden
  refine ⟨_, div_pos ?_ (pow_pos (add_pos fx fy) 2), H⟩
  have := mul_pos ha fy
  have := mul_pos fx hb
  nlinarith

theorem exists_deriv_bump {ρ q : ℝ} (hρ : 0 < ρ) (h0 : 0 < q) (h1 : q < ρ ^ 2) :
    ∃ d < 0, HasDerivAt (bump ρ) d q := by
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hq : q / ρ ^ 2 < 1 := (div_lt_one hρ2).2 h1
  have hq0 : 0 < q / ρ ^ 2 := div_pos h0 hρ2
  obtain ⟨d, hd, H⟩ := exists_deriv_smoothTransition (x := 1 - q / ρ ^ 2) (by linarith)
    (by linarith)
  refine ⟨d * -(1 / ρ ^ 2), mul_neg_of_pos_of_neg hd (neg_neg_of_pos (by positivity)), ?_⟩
  exact H.comp q (((hasDerivAt_id q).div_const (ρ ^ 2)).const_sub 1)

end SmoothAsphericalDimFour.Geometry
