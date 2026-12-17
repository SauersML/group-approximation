/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Two maps of the line

`turn x = x + 1`, and `push` is a piecewise linear map with period four that moves only the points
between `4n` and `4n + 2`:

* on `[0, 1/2]` it is `2 y`, on `[1/2, 1]` it is `y + 1/2`, on `[1, 2]` it is `y / 2 + 1`,
* on `[2, 4]` it is `y`.

On the circle `ℝ/4ℤ` both maps are, up to scale, elements of Thompson's group `T`. Which group they
generate is not needed. Write `p₀ = push`, `p₁ = turn push turn⁻¹`, `p₂ = turn p₁ turn⁻¹`. What is
needed are three facts:

1. `p₂ p₁ p₀ = p₁ p₂ p₀ p₁` (`push_relation`);
2. `(push turn⁻¹)^5 turn^4 = 1` (`turn_relation`): in five steps `push turn⁻¹` carries `[4, 5]` to
   `[3, 4]`, `[2, 3]`, `[3/2, 2]`, `[1, 3/2]` and `[0, 1]`;
3. there is a product `squeeze` of such maps such that `p₁` commutes with `squeeze^i p₀ squeeze^-i`
   for all `i ≥ 1` (`commute_squeeze`), because `squeeze` carries `[4n-1, 4n+2]` into `[4n-1, 4n]`.
-/

@[expose] public section

namespace BridsonQuestion116.Line

/-! ## The bump -/

/-- How far `push` moves the point `y` of `[0, 4]`. -/
noncomputable def bump (y : ℝ) : ℝ := max 0 (min y (min (1 / 2) (1 - y / 2)))

theorem bump_nonneg (y : ℝ) : 0 ≤ bump y := le_max_left _ _

theorem bump_of_nonpos {y : ℝ} (h : y ≤ 0) : bump y = 0 :=
  max_eq_left ((min_le_left _ _).trans h)

theorem bump_first {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) : bump y = y := by
  have h2 : y ≤ min (1 / 2) (1 - y / 2) := le_min h1 (by linarith)
  rw [bump, min_eq_left h2, max_eq_right h0]

theorem bump_middle {y : ℝ} (h0 : 1 / 2 ≤ y) (h1 : y ≤ 1) : bump y = 1 / 2 := by
  have h2 : (1 / 2 : ℝ) ≤ 1 - y / 2 := by linarith
  have h3 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  rw [bump, min_eq_left h2, min_eq_right h0, max_eq_right h3]

theorem bump_last {y : ℝ} (h0 : 1 ≤ y) (h1 : y ≤ 2) : bump y = 1 - y / 2 := by
  have h2 : 1 - y / 2 ≤ (1 / 2 : ℝ) := by linarith
  have h3 : 1 - y / 2 ≤ y := by linarith
  have h4 : 0 ≤ 1 - y / 2 := by linarith
  rw [bump, min_eq_right h2, min_eq_right h3, max_eq_right h4]

theorem bump_of_two_le {y : ℝ} (h : 2 ≤ y) : bump y = 0 := by
  have h2 : 1 - y / 2 ≤ 0 := by linarith
  exact max_eq_left (((min_le_right _ _).trans (min_le_right _ _)).trans h2)

theorem add_bump_lt {y y' : ℝ} (h : y < y') : y + bump y < y' + bump y' := by
  have a := min_le_left y (min (1 / 2) (1 - y / 2))
  have b := min_le_right y (min (1 / 2) (1 - y / 2))
  have c := min_le_left (1 / 2 : ℝ) (1 - y / 2)
  have d := min_le_right (1 / 2 : ℝ) (1 - y / 2)
  have e : min y (min (1 / 2) (1 - y / 2)) - (y' - y) / 2 ≤
      min y' (min (1 / 2) (1 - y' / 2)) :=
    le_min (by linarith) (le_min (by linarith) (by linarith))
  have e' : min y' (min (1 / 2) (1 - y' / 2)) ≤ bump y' := le_max_right _ _
  have h1 : bump y ≤ bump y' + (y' - y) / 2 :=
    max_le (by linarith [bump_nonneg y']) (by linarith)
  linarith

/-! ## The bump on `[i, i + 2]` -/

/-- The map that moves `[i, i + 2]` as `push` moves `[0, 2]`. -/
noncomputable def T (i y : ℝ) : ℝ := y + bump (y - i)

variable {i y : ℝ}

theorem T_left (h : y ≤ i) : T i y = y := by
  rw [T, bump_of_nonpos (by linarith), add_zero]

theorem T_first {w : ℝ} (h0 : i ≤ y) (h1 : y ≤ i + 1 / 2) (hw : 2 * y - i = w) : T i y = w := by
  rw [T, bump_first (by linarith) (by linarith), ← hw]
  ring

theorem T_middle {w : ℝ} (h0 : i + 1 / 2 ≤ y) (h1 : y ≤ i + 1) (hw : y + 1 / 2 = w) :
    T i y = w := by
  rw [T, bump_middle (by linarith) (by linarith), hw]

theorem T_last {w : ℝ} (h0 : i + 1 ≤ y) (h1 : y ≤ i + 2) (hw : y / 2 + i / 2 + 1 = w) :
    T i y = w := by
  rw [T, bump_last (by linarith) (by linarith), ← hw]
  ring

theorem T_right (h : i + 2 ≤ y) : T i y = y := by
  rw [T, bump_of_two_le (by linarith), add_zero]

theorem T_mono {y' : ℝ} (h : y ≤ y') : T i y ≤ T i y' := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · have h1 := add_bump_lt (show y - i < y' - i by linarith)
    change y + bump (y - i) ≤ y' + bump (y' - i)
    linarith

theorem le_T : y ≤ T i y := by
  have h := bump_nonneg (y - i)
  change y ≤ y + bump (y - i)
  linarith

theorem T_le (h : y ≤ i + 2) : T i y ≤ i + 2 :=
  (T_mono h).trans (T_right le_rfl).le

theorem T_le_four (hi : i ≤ 2) (h : y ≤ 4) : T i y ≤ 4 :=
  (T_mono h).trans (T_right (by linarith)).le

/-- The relation between the three maps, for one period. -/
theorem T_relation (h0 : 0 ≤ y) (h4 : y ≤ 4) :
    T 2 (T 1 (T 0 y)) = T 1 (T 2 (T 0 (T 1 y))) := by
  rcases le_total y (1 / 2) with h | h
  · have a1 : T 0 y = 2 * y := T_first (by linarith) (by linarith) (by ring)
    have a2 : T 1 (2 * y) = 2 * y := T_left (by linarith)
    have a3 : T 2 (2 * y) = 2 * y := T_left (by linarith)
    have b1 : T 1 y = y := T_left (by linarith)
    rw [b1, a1, a2, a3, a2]
  rcases le_total y 1 with h' | h'
  · have a1 : T 0 y = y + 1 / 2 := T_middle (by linarith) (by linarith) rfl
    have a2 : T 1 (y + 1 / 2) = 2 * y := T_first (by linarith) (by linarith) (by ring)
    have a3 : T 2 (2 * y) = 2 * y := T_left (by linarith)
    have b1 : T 1 y = y := T_left (by linarith)
    have b3 : T 2 (y + 1 / 2) = y + 1 / 2 := T_left (by linarith)
    rw [b1, a1, b3, a2, a3]
  rcases le_total y (3 / 2) with h'' | h''
  · have a1 : T 0 y = y / 2 + 1 := T_last (by linarith) (by linarith) (by ring)
    have a2 : T 1 (y / 2 + 1) = y / 2 + 3 / 2 := T_middle (by linarith) (by linarith) (by ring)
    have a3 : T 2 (y / 2 + 3 / 2) = y + 1 := T_first (by linarith) (by linarith) (by ring)
    have b1 : T 1 y = 2 * y - 1 := T_first (by linarith) (by linarith) rfl
    have b2 : T 0 (2 * y - 1) = y + 1 / 2 := T_last (by linarith) (by linarith) (by ring)
    have b3 : T 2 (y + 1 / 2) = y + 1 / 2 := T_left (by linarith)
    have b4 : T 1 (y + 1 / 2) = y + 1 := T_middle (by linarith) (by linarith) (by ring)
    rw [a1, a2, a3, b1, b2, b3, b4]
  rcases le_total y 2 with h2 | h2
  · have a1 : T 0 y = y / 2 + 1 := T_last (by linarith) (by linarith) (by ring)
    have a2 : T 1 (y / 2 + 1) = y / 2 + 3 / 2 := T_middle (by linarith) (by linarith) (by ring)
    have a3 : T 2 (y / 2 + 3 / 2) = y + 1 := T_first (by linarith) (by linarith) (by ring)
    have b1 : T 1 y = y + 1 / 2 := T_middle (by linarith) (by linarith) rfl
    have b2 : T 0 (y + 1 / 2) = y + 1 / 2 := T_right (by linarith)
    have b3 : T 2 (y + 1 / 2) = 2 * y - 1 := T_first (by linarith) (by linarith) (by ring)
    have b4 : T 1 (2 * y - 1) = y + 1 := T_last (by linarith) (by linarith) (by ring)
    rw [a1, a2, a3, b1, b2, b3, b4]
  have a1 : T 0 y = y := T_right (by linarith)
  rcases le_total y 3 with h3 | h3
  · have a2 : T 1 y = y / 2 + 3 / 2 := T_last (by linarith) (by linarith) (by ring)
    have a3 : T 2 (y / 2 + 3 / 2) = y / 2 + 2 := T_middle (by linarith) (by linarith) (by ring)
    have b2 : T 0 (y / 2 + 3 / 2) = y / 2 + 3 / 2 := T_right (by linarith)
    have b4 : T 1 (y / 2 + 2) = y / 2 + 2 := T_right (by linarith)
    rw [a1, a2, b2, a3, b4]
  · have a2 : T 1 y = y := T_right (by linarith)
    have a3 : T 2 y = y / 2 + 2 := T_last (by linarith) (by linarith) (by ring)
    have b4 : T 1 (y / 2 + 2) = y / 2 + 2 := T_right (by linarith)
    rw [a1, a2, a1, a3, b4]

/-! ## The map `push` -/

/-- The map `push` as a function. -/
noncomputable def pushFun (x : ℝ) : ℝ := x + bump (x - 4 * ⌊x / 4⌋)

theorem exists_rep (x : ℝ) : ∃ (n : ℤ) (y : ℝ), 0 ≤ y ∧ y < 4 ∧ x = 4 * n + y :=
  ⟨⌊x / 4⌋, x - 4 * ⌊x / 4⌋, by linarith [Int.floor_le (x / 4)],
    by linarith [Int.lt_floor_add_one (x / 4)], by ring⟩

theorem pushFun_eq (n : ℤ) (h0 : 0 ≤ y) (h4 : y ≤ 4) : pushFun (4 * n + y) = 4 * n + T 0 y := by
  rcases h4.lt_or_eq with h | rfl
  · have hn : ⌊(4 * n + y) / 4⌋ = n :=
      Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
    have e : 4 * (n : ℝ) + y - 4 * n = y - 0 := by ring
    rw [pushFun, hn, e, T, add_assoc]
  · have hn : ⌊(4 * (n : ℝ) + 4) / 4⌋ = n + 1 :=
      Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    have e : 4 * (n : ℝ) + 4 - 4 * ((n + 1 : ℤ) : ℝ) = 0 := by
      push_cast
      ring
    rw [pushFun, hn, e, bump_of_nonpos le_rfl, T_right (by norm_num), add_zero]

theorem strictMono_pushFun : StrictMono pushFun := by
  intro x x' hx
  obtain ⟨n, y, h0, h4, rfl⟩ := exists_rep x
  obtain ⟨n', y', h0', h4', rfl⟩ := exists_rep x'
  rw [pushFun_eq n h0 h4.le, pushFun_eq n' h0' h4'.le]
  have top : T 0 y < 4 := by
    have h := add_bump_lt (show y - 0 < 4 - 0 by linarith)
    rw [bump_of_two_le (show (2 : ℝ) ≤ 4 - 0 by norm_num)] at h
    change y + bump (y - 0) < 4
    linarith
  have bot : 0 ≤ T 0 y' := h0'.trans le_T
  rcases lt_trichotomy n n' with h | rfl | h
  · have h' : (n : ℝ) + 1 ≤ n' := by exact_mod_cast h
    linarith
  · have h := add_bump_lt (show y - 0 < y' - 0 by linarith)
    change 4 * (n : ℝ) + (y + bump (y - 0)) < 4 * n + (y' + bump (y' - 0))
    linarith
  · have h' : (n' : ℝ) + 1 ≤ n := by exact_mod_cast h
    linarith

theorem surjective_pushFun : Function.Surjective pushFun := by
  intro x
  obtain ⟨n, y, h0, h4, rfl⟩ := exists_rep x
  rcases le_total y 1 with h | h
  · refine ⟨4 * n + y / 2, ?_⟩
    rw [pushFun_eq n (by linarith) (by linarith),
      T_first (w := y) (by linarith) (by linarith) (by ring)]
  rcases le_total y (3 / 2) with h' | h'
  · refine ⟨4 * n + (y - 1 / 2), ?_⟩
    rw [pushFun_eq n (by linarith) (by linarith),
      T_middle (w := y) (by linarith) (by linarith) (by ring)]
  rcases le_total y 2 with h2 | h2
  · refine ⟨4 * n + (2 * y - 2), ?_⟩
    rw [pushFun_eq n (by linarith) (by linarith),
      T_last (w := y) (by linarith) (by linarith) (by ring)]
  · refine ⟨4 * n + y, ?_⟩
    rw [pushFun_eq n h0 h4.le, T_right (by linarith)]

/-- The map `push`: it has period four and moves only the points between `4n` and `4n + 2`. -/
noncomputable def push : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective pushFun strictMono_pushFun surjective_pushFun

/-- The translation by one. -/
noncomputable def turn : ℝ ≃o ℝ := OrderIso.addRight 1

theorem turn_apply (x : ℝ) : turn x = x + 1 := rfl

theorem turn_inv_apply (x : ℝ) : turn⁻¹ x = x - 1 := by
  apply turn.injective
  rw [RelIso.apply_inv_self, turn_apply, sub_add_cancel]

theorem turn_pow_apply (n : ℕ) (x : ℝ) : (turn ^ n) x = x + n := by
  induction n generalizing x with
  | zero => rw [pow_zero, RelIso.one_apply, Nat.cast_zero, add_zero]
  | succ n ih =>
    rw [pow_succ, RelIso.mul_apply, ih, turn_apply]
    push_cast
    ring

theorem turn_four_apply (x : ℝ) : (turn ^ 4) x = x + 4 := by
  rw [turn_pow_apply]
  norm_num

theorem push_apply (x : ℝ) : push x = pushFun x :=
  congrFun (StrictMono.coe_orderIsoOfSurjective pushFun strictMono_pushFun surjective_pushFun) x

theorem push_eq (n : ℤ) (h0 : 0 ≤ y) (h4 : y ≤ 4) : push (4 * n + y) = 4 * n + T 0 y := by
  rw [push_apply, pushFun_eq n h0 h4]

/-- The map `push`, moved by `i`. -/
theorem push_shift (n : ℤ) (hi : 0 ≤ i) (hi' : i ≤ 2) (h0 : 0 ≤ y) (h4 : y ≤ 4) :
    push (4 * n + y - i) + i = 4 * n + T i y := by
  rcases le_total i y with h | h
  · have e : 4 * (n : ℝ) + y - i = 4 * n + (y - i) := by ring
    rw [e, push_eq n (by linarith) (by linarith), T, T, sub_zero]
    ring
  · have e : 4 * (n : ℝ) + y - i = 4 * ((n - 1 : ℤ) : ℝ) + (y - i + 4) := by
      push_cast
      ring
    rw [e, push_eq (n - 1) (by linarith) (by linarith), T_right (by linarith), T_left h]
    push_cast
    ring

/-- The map `push`, moved by one. -/
noncomputable def push₁ : ℝ ≃o ℝ := turn * push * turn⁻¹

/-- The map `push`, moved by two. -/
noncomputable def push₂ : ℝ ≃o ℝ := turn * push₁ * turn⁻¹

/-! The values of products are found by rewriting. If the kernel had to find them by unfolding, it would
compare the maps themselves. -/

theorem push₁_apply (x : ℝ) : push₁ x = turn (push (turn⁻¹ x)) := by
  rw [push₁, RelIso.mul_apply, RelIso.mul_apply]

theorem push₂_apply (x : ℝ) : push₂ x = turn (push₁ (turn⁻¹ x)) := by
  rw [push₂, RelIso.mul_apply, RelIso.mul_apply]

theorem push₁_eq (n : ℤ) (h0 : 0 ≤ y) (h4 : y ≤ 4) : push₁ (4 * n + y) = 4 * n + T 1 y := by
  rw [push₁_apply, turn_inv_apply, turn_apply]
  exact push_shift n (by norm_num) (by norm_num) h0 h4

theorem push₂_eq (n : ℤ) (h0 : 0 ≤ y) (h4 : y ≤ 4) : push₂ (4 * n + y) = 4 * n + T 2 y := by
  rw [push₂_apply, push₁_apply, turn_inv_apply, turn_inv_apply, turn_apply, turn_apply,
    ← push_shift n (by norm_num) le_rfl h0 h4]
  have e : 4 * (n : ℝ) + y - 1 - 1 = 4 * n + y - 2 := by ring
  rw [e]
  ring

/-! ## The three facts -/

/-- **First fact.** -/
theorem push_relation : push₂ * push₁ * push = push₁ * push₂ * push * push₁ := by
  refine RelIso.ext fun x ↦ ?_
  obtain ⟨n, y, h0, h4, rfl⟩ := exists_rep x
  rw [RelIso.mul_apply, RelIso.mul_apply, RelIso.mul_apply, RelIso.mul_apply, RelIso.mul_apply]
  have p0 : ∀ {u : ℝ}, 0 ≤ u → 0 ≤ T 0 u := fun h ↦ h.trans le_T
  have p1 : ∀ {u : ℝ}, 0 ≤ u → 0 ≤ T 1 u := fun h ↦ h.trans le_T
  have p2 : ∀ {u : ℝ}, 0 ≤ u → 0 ≤ T 2 u := fun h ↦ h.trans le_T
  have q0 : ∀ {u : ℝ}, u ≤ 4 → T 0 u ≤ 4 := fun h ↦ T_le_four (by norm_num) h
  have q1 : ∀ {u : ℝ}, u ≤ 4 → T 1 u ≤ 4 := fun h ↦ T_le_four (by norm_num) h
  have q2 : ∀ {u : ℝ}, u ≤ 4 → T 2 u ≤ 4 := fun h ↦ T_le_four le_rfl h
  have h4' := h4.le
  rw [push_eq n h0 h4', push₁_eq n (p0 h0) (q0 h4'), push₂_eq n (p1 (p0 h0)) (q1 (q0 h4')),
    push₁_eq n h0 h4', push_eq n (p1 h0) (q1 h4'), push₂_eq n (p0 (p1 h0)) (q0 (q1 h4')),
    push₁_eq n (p2 (p0 (p1 h0))) (q2 (q0 (q1 h4'))), T_relation h0 h4']

/-- One step of the rotation of order five, on `[c + 1, c + 5]` with `c = 4n`. -/
theorem step_eq {x w : ℝ} (n : ℤ) (h0 : 4 * n + 1 ≤ x) (h4 : x ≤ 4 * n + 5)
    (hw : T 0 (x - 1 - 4 * n) = w - 4 * n) : push (turn⁻¹ x) = w := by
  have e : x - 1 = 4 * n + (x - 1 - 4 * n) := by ring
  rw [turn_inv_apply, e, push_eq n (by linarith) (by linarith), hw]
  ring

theorem step_first {x w : ℝ} (n : ℤ) (h0 : 4 * n + 1 ≤ x) (h1 : x ≤ 4 * n + 3 / 2)
    (hw : 2 * x - 4 * n - 2 = w) : push (turn⁻¹ x) = w :=
  step_eq n h0 (by linarith) (T_first (by linarith) (by linarith) (by linarith))

theorem step_middle {x w : ℝ} (n : ℤ) (h0 : 4 * n + 3 / 2 ≤ x) (h1 : x ≤ 4 * n + 2)
    (hw : x - 1 / 2 = w) : push (turn⁻¹ x) = w :=
  step_eq n (by linarith) (by linarith) (T_middle (by linarith) (by linarith) (by linarith))

theorem step_last {x w : ℝ} (n : ℤ) (h0 : 4 * n + 2 ≤ x) (h1 : x ≤ 4 * n + 3)
    (hw : x / 2 + 2 * n + 1 / 2 = w) : push (turn⁻¹ x) = w :=
  step_eq n (by linarith) (by linarith) (T_last (by linarith) (by linarith) (by linarith))

theorem step_right {x w : ℝ} (n : ℤ) (h0 : 4 * n + 3 ≤ x) (h1 : x ≤ 4 * n + 5)
    (hw : x - 1 = w) : push (turn⁻¹ x) = w :=
  step_eq n (by linarith) h1 ((T_right (by linarith)).trans (by linarith))

/-- Five steps move every point by `-4`. -/
theorem five_steps (x : ℝ) :
    push (turn⁻¹ (push (turn⁻¹ (push (turn⁻¹ (push (turn⁻¹ (push (turn⁻¹ x))))))))) = x - 4 := by
  obtain ⟨n, y, h0, h4, hx⟩ := exists_rep (x - 1)
  have hm : ((n - 1 : ℤ) : ℝ) = n - 1 := by simp
  rcases le_total y (1 / 2) with h | h
  · have s1 : push (turn⁻¹ x) = 2 * x - 4 * n - 2 :=
      step_first n (by linarith) (by linarith) (by ring)
    have s2 : push (turn⁻¹ (2 * x - 4 * n - 2)) = 2 * x - 4 * n - 3 :=
      step_right (n - 1) (by linarith) (by linarith) (by ring)
    have s3 : push (turn⁻¹ (2 * x - 4 * n - 3)) = 2 * x - 4 * n - 4 :=
      step_right (n - 1) (by linarith) (by linarith) (by ring)
    have s4 : push (turn⁻¹ (2 * x - 4 * n - 4)) = x - 7 / 2 :=
      step_last (n - 1) (by linarith) (by linarith) (by rw [hm]; ring)
    have s5 : push (turn⁻¹ (x - 7 / 2)) = x - 4 :=
      step_middle (n - 1) (by linarith) (by linarith) (by ring)
    rw [s1, s2, s3, s4, s5]
  rcases le_total y 1 with h' | h'
  · have s1 : push (turn⁻¹ x) = x - 1 / 2 :=
      step_middle n (by linarith) (by linarith) (by ring)
    have s2 : push (turn⁻¹ (x - 1 / 2)) = 2 * x - 4 * n - 3 :=
      step_first n (by linarith) (by linarith) (by ring)
    have s3 : push (turn⁻¹ (2 * x - 4 * n - 3)) = 2 * x - 4 * n - 4 :=
      step_right (n - 1) (by linarith) (by linarith) (by ring)
    have s4 : push (turn⁻¹ (2 * x - 4 * n - 4)) = 2 * x - 4 * n - 5 :=
      step_right (n - 1) (by linarith) (by linarith) (by ring)
    have s5 : push (turn⁻¹ (2 * x - 4 * n - 5)) = x - 4 :=
      step_last (n - 1) (by linarith) (by linarith) (by rw [hm]; ring)
    rw [s1, s2, s3, s4, s5]
  rcases le_total y 2 with h2 | h2
  · have s1 : push (turn⁻¹ x) = x / 2 + 2 * n + 1 / 2 :=
      step_last n (by linarith) (by linarith) (by ring)
    have s2 : push (turn⁻¹ (x / 2 + 2 * n + 1 / 2)) = x / 2 + 2 * n :=
      step_middle n (by linarith) (by linarith) (by ring)
    have s3 : push (turn⁻¹ (x / 2 + 2 * n)) = x - 2 :=
      step_first n (by linarith) (by linarith) (by ring)
    have s4 : push (turn⁻¹ (x - 2)) = x - 3 :=
      step_right (n - 1) (by linarith) (by linarith) (by ring)
    have s5 : push (turn⁻¹ (x - 3)) = x - 4 :=
      step_right (n - 1) (by linarith) (by linarith) (by ring)
    rw [s1, s2, s3, s4, s5]
  rcases le_total y 3 with h3 | h3
  · have s1 : push (turn⁻¹ x) = x - 1 :=
      step_right n (by linarith) (by linarith) (by ring)
    have s2 : push (turn⁻¹ (x - 1)) = x / 2 + 2 * n :=
      step_last n (by linarith) (by linarith) (by ring)
    have s3 : push (turn⁻¹ (x / 2 + 2 * n)) = x / 2 + 2 * n - 1 / 2 :=
      step_middle n (by linarith) (by linarith) (by ring)
    have s4 : push (turn⁻¹ (x / 2 + 2 * n - 1 / 2)) = x - 3 :=
      step_first n (by linarith) (by linarith) (by ring)
    have s5 : push (turn⁻¹ (x - 3)) = x - 4 :=
      step_right (n - 1) (by linarith) (by linarith) (by ring)
    rw [s1, s2, s3, s4, s5]
  · have s1 : push (turn⁻¹ x) = x - 1 :=
      step_right n (by linarith) (by linarith) (by ring)
    have s2 : push (turn⁻¹ (x - 1)) = x - 2 :=
      step_right n (by linarith) (by linarith) (by ring)
    have s3 : push (turn⁻¹ (x - 2)) = x / 2 + 2 * n - 1 / 2 :=
      step_last n (by linarith) (by linarith) (by ring)
    have s4 : push (turn⁻¹ (x / 2 + 2 * n - 1 / 2)) = x / 2 + 2 * n - 1 :=
      step_middle n (by linarith) (by linarith) (by ring)
    have s5 : push (turn⁻¹ (x / 2 + 2 * n - 1)) = x - 4 :=
      step_first n (by linarith) (by linarith) (by ring)
    rw [s1, s2, s3, s4, s5]

theorem pow_five_apply (a : ℝ ≃o ℝ) (x : ℝ) : (a ^ 5) x = a (a (a (a (a x)))) := by
  rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_one, RelIso.mul_apply, RelIso.mul_apply,
    RelIso.mul_apply, RelIso.mul_apply]

/-- **Second fact.** -/
theorem turn_relation : (push * turn⁻¹) ^ 5 * turn ^ 4 = 1 := by
  refine RelIso.ext fun x ↦ ?_
  rw [RelIso.mul_apply, turn_four_apply, pow_five_apply, RelIso.mul_apply, RelIso.mul_apply,
    RelIso.mul_apply, RelIso.mul_apply, RelIso.mul_apply, five_steps, add_sub_cancel_right,
    RelIso.one_apply]

/-- The inverse of `squeeze`. -/
noncomputable def stretch : ℝ ≃o ℝ := push₁ * push * push * (turn⁻¹ * push * turn)

/-- A map that carries `[4n-1, 4n+2]` to `[4n-1, 4n]`. -/
noncomputable def squeeze : ℝ ≃o ℝ := stretch⁻¹

theorem stretch_apply (x : ℝ) : stretch x = push₁ (push (push (turn⁻¹ (push (turn x))))) := by
  rw [stretch, RelIso.mul_apply, RelIso.mul_apply, RelIso.mul_apply, RelIso.mul_apply, RelIso.mul_apply]

theorem squeeze_stretch (x : ℝ) : squeeze (stretch x) = x := by
  rw [squeeze, RelIso.inv_apply_self]

theorem stretch_left (n : ℤ) : stretch (4 * n - 1) = 4 * n - 1 := by
  have a1 : push (4 * n) = 4 * n := by
    have h := push_eq n le_rfl (by norm_num : (0 : ℝ) ≤ 4)
    rwa [T_left le_rfl, add_zero] at h
  have a2 : push (4 * n - 1) = 4 * n - 1 := by
    have h := push_eq (n - 1) (by norm_num : (0 : ℝ) ≤ 3) (by norm_num)
    rw [T_right (by norm_num)] at h
    push_cast at h
    have e : 4 * ((n : ℝ) - 1) + 3 = 4 * n - 1 := by ring
    rwa [e] at h
  have a3 : push₁ (4 * n - 1) = 4 * n - 1 := by
    have h := push₁_eq (n - 1) (by norm_num : (0 : ℝ) ≤ 3) (by norm_num)
    rw [T_right (by norm_num)] at h
    push_cast at h
    have e : 4 * ((n : ℝ) - 1) + 3 = 4 * n - 1 := by ring
    rwa [e] at h
  rw [stretch_apply, turn_apply, sub_add_cancel, a1, turn_inv_apply, a2, a2, a3]

theorem stretch_right (n : ℤ) : stretch (4 * n) = 4 * n + 2 := by
  have a1 : push (4 * n + 1) = 4 * n + 3 / 2 := by
    rw [push_eq n (by norm_num) (by norm_num),
      T_middle (w := 3 / 2) (by norm_num) (by norm_num) (by norm_num)]
  have a2 : push (4 * n + 1 / 2) = 4 * n + 1 := by
    rw [push_eq n (by norm_num) (by norm_num),
      T_first (w := 1) (by norm_num) (by norm_num) (by norm_num)]
  have a3 : push₁ (4 * n + 3 / 2) = 4 * n + 2 := by
    rw [push₁_eq n (by norm_num) (by norm_num),
      T_first (w := 2) (by norm_num) (by norm_num) (by norm_num)]
  have e : 4 * (n : ℝ) + 3 / 2 - 1 = 4 * n + 1 / 2 := by ring
  rw [stretch_apply, turn_apply, a1, turn_inv_apply, e, a2, a1, a3]

theorem squeeze_mem (n : ℤ) {x : ℝ} (h0 : 4 * n - 1 ≤ x) (h2 : x ≤ 4 * n + 2) :
    4 * n - 1 ≤ squeeze x ∧ squeeze x ≤ 4 * n := by
  constructor
  · have h := squeeze.monotone h0
    have e : squeeze (4 * n - 1) = 4 * n - 1 := by
      conv_lhs => rw [← stretch_left n]
      exact squeeze_stretch _
    rwa [e] at h
  · have h := squeeze.monotone h2
    have e : squeeze (4 * n + 2) = 4 * n := by
      rw [← stretch_right n]
      exact squeeze_stretch _
    rwa [e] at h

theorem squeeze_pow_mem (n : ℤ) {x : ℝ} (h0 : 4 * n - 1 ≤ x) (h2 : x ≤ 4 * n + 2) (i : ℕ) :
    4 * n - 1 ≤ (squeeze ^ (i + 1)) x ∧ (squeeze ^ (i + 1)) x ≤ 4 * n := by
  induction i with
  | zero =>
    rw [zero_add, pow_one]
    exact squeeze_mem n h0 h2
  | succ i ih =>
    have h3 : (squeeze ^ (i + 1)) x ≤ 4 * n + 2 := by linarith [ih.2]
    rw [pow_succ', RelIso.mul_apply]
    exact squeeze_mem n ih.1 h3

/-- Two maps commute if every point is fixed by one of them. -/
theorem commute_of_disjoint {a b : ℝ ≃o ℝ} (h : ∀ x, a x = x ∨ b x = x) : Commute a b := by
  refine (RelIso.ext fun x ↦ ?_ : a * b = b * a)
  rw [RelIso.mul_apply, RelIso.mul_apply]
  rcases h x with hx | hx
  · rw [hx]
    rcases h (b x) with h1 | h1
    · exact h1
    · have h2 : b x = x := b.injective h1
      rw [h2, hx]
  · rw [hx]
    rcases h (a x) with h1 | h1
    · have h2 : a x = x := a.injective h1
      rw [h2, hx]
    · exact h1.symm

/-- **Third fact.** -/
theorem commute_squeeze (i : ℕ) (hi : 1 ≤ i) :
    Commute push₁ (squeeze ^ i * push * (squeeze ^ i)⁻¹) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  refine commute_of_disjoint fun x ↦ ?_
  obtain ⟨n, y, h0, h4, hy⟩ := exists_rep ((squeeze ^ (j + 1))⁻¹ x)
  rcases le_total y 2 with h | h
  · left
    have hs := squeeze_pow_mem n (x := (squeeze ^ (j + 1))⁻¹ x) (by linarith) (by linarith) j
    rw [RelIso.apply_inv_self] at hs
    have hp := push₁_eq (n - 1) (y := x - 4 * n + 4) (by linarith [hs.1]) (by linarith [hs.2])
    rw [T_right (by linarith [hs.1])] at hp
    push_cast at hp
    have e : 4 * ((n : ℝ) - 1) + (x - 4 * n + 4) = x := by ring
    rwa [e] at hp
  · right
    have hp : push ((squeeze ^ (j + 1))⁻¹ x) = (squeeze ^ (j + 1))⁻¹ x := by
      rw [hy, push_eq n h0 h4.le, T_right (by linarith)]
    rw [RelIso.mul_apply, RelIso.mul_apply, hp, RelIso.apply_inv_self]

/-! ## The period -/

/-- `push` commutes with the translation by four. -/
theorem push_add_four (x : ℝ) : push (x + 4) = push x + 4 := by
  obtain ⟨n, y, h0, h4, rfl⟩ := exists_rep x
  have e : 4 * (n : ℝ) + y + 4 = 4 * ((n + 1 : ℤ) : ℝ) + y := by
    push_cast
    ring
  rw [e, push_eq (n + 1) h0 h4.le, push_eq n h0 h4.le]
  push_cast
  ring

theorem commute_push_turn_four : Commute push (turn ^ 4) := by
  refine (RelIso.ext fun x ↦ ?_ : push * turn ^ 4 = turn ^ 4 * push)
  rw [RelIso.mul_apply, RelIso.mul_apply, turn_four_apply, turn_four_apply, push_add_four]

theorem turn_four_zpow_apply (m : ℤ) (x : ℝ) : ((turn ^ 4) ^ m) x = x + 4 * m := by
  induction m using Int.induction_on generalizing x with
  | zero => rw [zpow_zero, RelIso.one_apply, Int.cast_zero, mul_zero, add_zero]
  | succ m ih =>
    rw [zpow_add_one, RelIso.mul_apply, ih, turn_four_apply]
    push_cast
    ring
  | pred m ih =>
    have h : (turn ^ 4)⁻¹ x = x - 4 := by
      apply (turn ^ 4).injective
      rw [RelIso.apply_inv_self, turn_four_apply, sub_add_cancel]
    rw [zpow_sub_one, RelIso.mul_apply, h, ih]
    push_cast
    ring

end BridsonQuestion116.Line
