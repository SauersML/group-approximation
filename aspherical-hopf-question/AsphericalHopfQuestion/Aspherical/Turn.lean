/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.WSpace

/-!
# Turning the pairs, and the flow on `Theta`

`Theta.lean` writes the two coordinates of a pair as one complex number `om y`, and defines `rot a`: multiply each
`om y` by `exp (2 π i a y)`. This file proves the rules of calculation:

* `coord_om_eq`, `om_rot_apply`, `rot_rot`: the pair is determined by `om y`, and `rot` is an action of `ℝ^V`;
* `om_near`: if `‖om y‖ ≤ 1/2`, then both coordinates of the pair are positive and less than `1`; if `‖om y‖ ≤ 5/16`,
  they lie in `[1/5, 4/5]`;
* `rot_mem_Theta`: `Theta` is kept, if only pairs with `‖om y‖ ≤ 1/2` turn;
* `flow_mem_Theta`, `flow_flow`: the flow is an action of `ℝ` on `Theta`.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

noncomputable section

/-! ## One pair -/

theorem coord_tt (z : ℂ) : coord z true = (1 - z.re + z.im) / 2 := if_pos rfl

theorem coord_ff (z : ℂ) : coord z false = (1 - z.re - z.im) / 2 := if_neg Bool.false_ne_true

theorem coord_continuous (b : Bool) : Continuous fun z : ℂ => coord z b := by
  cases b
  · have e : (fun z : ℂ => coord z false) = fun z => (1 - z.re - z.im) / 2 := funext coord_ff
    rw [e]
    exact ((continuous_const.sub Complex.continuous_re).sub Complex.continuous_im).div_const 2
  · have e : (fun z : ℂ => coord z true) = fun z => (1 - z.re + z.im) / 2 := funext coord_tt
    rw [e]
    exact ((continuous_const.sub Complex.continuous_re).add Complex.continuous_im).div_const 2

namespace Sphere

variable {V I : Type} {G : SimpleGraph V} (S : Sphere G I)

theorem om_re (y : V) (x : S.U → ℝ) : (S.om y x).re = 1 - x (S.ι (y, true)) - x (S.ι (y, false)) := rfl

theorem om_im (y : V) (x : S.U → ℝ) : (S.om y x).im = x (S.ι (y, true)) - x (S.ι (y, false)) := rfl

/-- The coordinates of a pair can be read from `om`. -/
theorem coord_om_eq (y : V) (b : Bool) (x : S.U → ℝ) : coord (S.om y x) b = x (S.ι (y, b)) := by
  cases b
  · rw [coord_ff, om_re, om_im]
    ring
  · rw [coord_tt, om_re, om_im]
    ring

/-- The square of the norm of `om` is twice the square of the distance from the middle of the square. -/
theorem norm_om_sq (y : V) (x : S.U → ℝ) :
    ‖S.om y x‖ ^ 2 = 2 * ((x (S.ι (y, true)) - 1 / 2) ^ 2 + (x (S.ι (y, false)) - 1 / 2) ^ 2) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, om_re, om_im]
  ring

/-- Each coordinate of the pair is at most as far from `1/2` as `om` says. -/
theorem coord_dist_sq (y : V) (b : Bool) (x : S.U → ℝ) :
    2 * (x (S.ι (y, b)) - 1 / 2) ^ 2 ≤ ‖S.om y x‖ ^ 2 := by
  rw [norm_om_sq]
  cases b
  · nlinarith [sq_nonneg (x (S.ι (y, true)) - 1 / 2)]
  · nlinarith [sq_nonneg (x (S.ι (y, false)) - 1 / 2)]

/-- If `‖om y‖ ≤ 1/2`, then both coordinates are positive and less than `1`. -/
theorem om_near {y : V} {x : S.U → ℝ} (h : ‖S.om y x‖ ≤ 1 / 2) (b : Bool) :
    0 < x (S.ι (y, b)) ∧ x (S.ι (y, b)) < 1 := by
  have h1 := S.coord_dist_sq y b x
  have h2 : ‖S.om y x‖ ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  constructor <;> nlinarith

/-- If `‖om y‖ ≤ 5/16`, then both coordinates lie in `[1/5, 4/5]`. -/
theorem om_near' {y : V} {x : S.U → ℝ} (h : ‖S.om y x‖ ≤ 5 / 16) (b : Bool) :
    1 / 5 ≤ x (S.ι (y, b)) ∧ x (S.ι (y, b)) ≤ 4 / 5 := by
  have h1 := S.coord_dist_sq y b x
  have h2 : ‖S.om y x‖ ^ 2 ≤ (5 / 16) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  constructor <;> nlinarith

/-! ## Turning -/

/-- The unit complex number of the angle `2 π t`. -/
def turn (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * t * Complex.I)

theorem turn_zero : turn 0 = 1 := by
  unfold turn
  rw [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]

theorem turn_add (s t : ℝ) : turn (s + t) = turn s * turn t := by
  unfold turn
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem norm_turn (t : ℝ) : ‖turn t‖ = 1 := by
  have h : turn t = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
    simp only [turn, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

theorem continuous_turn : Continuous turn := by
  show Continuous fun t : ℝ => Complex.exp (2 * Real.pi * t * Complex.I)
  fun_prop

theorem rot_pair (a : V → ℝ) (x : S.U → ℝ) (y : V) (b : Bool) :
    S.rot a x (S.ι (y, b)) = coord (turn (a y) * S.om y x) b :=
  S.ι.injective.extend_apply _ _ (y, b)

/-- Coordinates outside of the pairs do not move. -/
theorem rot_of_ne (a : V → ℝ) (x : S.U → ℝ) {v : S.U} (h : ∀ e, S.ι e ≠ v) : S.rot a x v = x v :=
  Function.extend_apply' _ _ _ fun ⟨e, he⟩ => h e he

theorem om_rot_apply (a : V → ℝ) (x : S.U → ℝ) (y : V) : S.om y (S.rot a x) = turn (a y) * S.om y x := by
  apply Complex.ext
  · rw [om_re, rot_pair, rot_pair, coord_tt, coord_ff]
    ring
  · rw [om_im, rot_pair, rot_pair, coord_tt, coord_ff]
    ring

theorem norm_om_rot (a : V → ℝ) (x : S.U → ℝ) (y : V) : ‖S.om y (S.rot a x)‖ = ‖S.om y x‖ := by
  rw [om_rot_apply, norm_mul, norm_turn, one_mul]

/-- A pair with the angle `0` does not move. -/
theorem rot_of_zero {a : V → ℝ} (x : S.U → ℝ) {y : V} (h : a y = 0) (b : Bool) :
    S.rot a x (S.ι (y, b)) = x (S.ι (y, b)) := by
  rw [rot_pair, h, turn_zero, one_mul, coord_om_eq]

/-- Every vertex of the sphere is in a pair, or in none. -/
theorem pair_or (v : S.U) : (∃ y b, S.ι (y, b) = v) ∨ ∀ e, S.ι e ≠ v := by
  by_cases h : ∃ e, S.ι e = v
  · obtain ⟨⟨y, b⟩, he⟩ := h
    exact Or.inl ⟨y, b, he⟩
  · exact Or.inr fun e he => h ⟨e, he⟩

theorem rot_zero (x : S.U → ℝ) : S.rot 0 x = x := by
  funext v
  rcases S.pair_or v with ⟨y, b, rfl⟩ | h
  · exact S.rot_of_zero x rfl b
  · exact S.rot_of_ne 0 x h

theorem rot_rot (a a' : V → ℝ) (x : S.U → ℝ) : S.rot a (S.rot a' x) = S.rot (a + a') x := by
  funext v
  rcases S.pair_or v with ⟨y, b, rfl⟩ | h
  · rw [rot_pair, rot_pair, om_rot_apply, Pi.add_apply, turn_add, mul_assoc]
  · rw [S.rot_of_ne a _ h, S.rot_of_ne a' _ h, S.rot_of_ne (a + a') _ h]

/-! ## Turning keeps the ball and `Theta` -/

/-- If only pairs with `‖om y‖ ≤ 1/2` turn, then the support stays the same. -/
theorem rot_eq_zero_iff {a : V → ℝ} {x : S.U → ℝ} (ha : ∀ y, a y ≠ 0 → ‖S.om y x‖ ≤ 1 / 2) (v : S.U) :
    S.rot a x v = 0 ↔ x v = 0 := by
  rcases S.pair_or v with ⟨y, b, rfl⟩ | h
  · by_cases hy : a y = 0
    · rw [S.rot_of_zero x hy b]
    · have h1 := ha y hy
      have h2 := (S.om_near h1 b).1.ne'
      have h3 := (S.om_near ((S.norm_om_rot a x y).le.trans h1) b).1.ne'
      exact ⟨fun h => absurd h h3, fun h => absurd h h2⟩
  · rw [S.rot_of_ne a x h]

theorem rot_mem_Ball {a : V → ℝ} {x : S.U → ℝ} (hx : x ∈ S.Ball)
    (ha : ∀ y, a y ≠ 0 → ‖S.om y x‖ ≤ 1 / 2) : S.rot a x ∈ S.Ball := by
  obtain ⟨⟨h0, hc⟩, h1⟩ := hx
  have key : ∀ v, 0 ≤ S.rot a x v ∧ S.rot a x v ≤ 1 := by
    intro v
    rcases S.pair_or v with ⟨y, b, rfl⟩ | h
    · by_cases hy : a y = 0
      · rw [S.rot_of_zero x hy b]
        exact ⟨h0 _, h1 _⟩
      · have h2 := S.om_near ((S.norm_om_rot a x y).le.trans (ha y hy)) b
        exact ⟨h2.1.le, h2.2.le⟩
    · rw [S.rot_of_ne a x h]
      exact ⟨h0 _, h1 _⟩
  refine ⟨⟨fun v => (key v).1, fun v w hvw hadj => ?_⟩, fun v => (key v).2⟩
  rw [S.rot_eq_zero_iff ha, S.rot_eq_zero_iff ha]
  exact hc v w hvw hadj

theorem rot_mem_Theta {a : V → ℝ} {x : S.U → ℝ} (hx : x ∈ S.Theta)
    (ha : ∀ y, a y ≠ 0 → ‖S.om y x‖ ≤ 1 / 2) : S.rot a x ∈ S.Theta := by
  obtain ⟨hB, h1, y, hy⟩ := hx
  refine ⟨S.rot_mem_Ball hB ha, fun z => ?_, y, ?_⟩
  · rw [S.norm_om_rot]
    exact h1 z
  · rw [S.norm_om_rot]
    exact hy

/-! ## The flow -/

theorem wt_nonneg (y : V) (x : S.U → ℝ) : 0 ≤ S.wt y x := le_max_left _ _

theorem wt_rot (a : V → ℝ) (x : S.U → ℝ) (y : V) : S.wt y (S.rot a x) = S.wt y x := by
  unfold wt
  rw [S.norm_om_rot]

variable [Fintype V]

theorem nwt_rot (a : V → ℝ) (x : S.U → ℝ) (y : V) : S.nwt y (S.rot a x) = S.nwt y x := by
  unfold nwt
  simp only [S.wt_rot]

/-- On `Theta` the sum of the weights is positive. -/
theorem sum_wt_pos {x : S.U → ℝ} (hx : x ∈ S.Theta) : 0 < ∑ y, S.wt y x := by
  obtain ⟨-, -, y, hy⟩ := hx
  refine Finset.sum_pos' (fun z _ => S.wt_nonneg z x) ⟨y, Finset.mem_univ y, ?_⟩
  unfold wt
  rw [hy]
  exact lt_max_of_lt_right (by norm_num)

theorem sum_nwt {x : S.U → ℝ} (hx : x ∈ S.Theta) : ∑ y, S.nwt y x = 1 := by
  unfold nwt
  rw [← Finset.sum_div]
  exact div_self (S.sum_wt_pos hx).ne'

/-- Only pairs with `‖om y‖ < 5/16` have a weight. -/
theorem om_lt_of_nwt {x : S.U → ℝ} {y : V} (h : S.nwt y x ≠ 0) : ‖S.om y x‖ < 5 / 16 := by
  by_contra h1
  refine h ?_
  have h2 : S.wt y x = 0 := max_eq_left (by linarith [not_lt.1 h1])
  unfold nwt
  rw [h2, zero_div]

theorem flow_near {s : ℝ} {x : S.U → ℝ} (y : V) (h : s * S.nwt y x ≠ 0) : ‖S.om y x‖ ≤ 1 / 2 :=
  (S.om_lt_of_nwt (right_ne_zero_of_mul h)).le.trans (by norm_num)

/-- **The flow keeps `Theta`.** -/
theorem flow_mem_Theta {x : S.U → ℝ} (hx : x ∈ S.Theta) (s : ℝ) : S.flow s x ∈ S.Theta :=
  S.rot_mem_Theta hx S.flow_near

theorem om_flow (s : ℝ) (x : S.U → ℝ) (y : V) : S.om y (S.flow s x) = turn (s * S.nwt y x) * S.om y x :=
  S.om_rot_apply _ x y

theorem norm_om_flow (s : ℝ) (x : S.U → ℝ) (y : V) : ‖S.om y (S.flow s x)‖ = ‖S.om y x‖ :=
  S.norm_om_rot _ x y

theorem flow_zero (x : S.U → ℝ) : S.flow 0 x = x := by
  have h : (fun y => 0 * S.nwt y x) = 0 := funext fun y => zero_mul _
  unfold flow
  rw [h]
  exact S.rot_zero x

/-- **The flow is an action of `ℝ`.** -/
theorem flow_flow (s t : ℝ) (x : S.U → ℝ) : S.flow s (S.flow t x) = S.flow (s + t) x := by
  have h : S.flow s (S.flow t x) = S.rot (fun y => s * S.nwt y x) (S.flow t x) := by
    unfold flow
    simp only [S.nwt_rot]
  rw [h]
  unfold flow
  rw [S.rot_rot]
  congr 1
  funext y
  exact (add_mul _ _ _).symm

end Sphere

end

end AsphericalHopfQuestion.Aspherical
