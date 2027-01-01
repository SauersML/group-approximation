/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Exact.ValleyStatement
public import FiniteRangeExclusion.Growth.Rings.Semigroup

/-!
# The mean height is supermodular in the heights of the start: proofs

One ring of the two clocks at the site `x` changes `u` into `turn c x u`.  If `u` satisfies both
families of `Valley c`, then so does `turn c x u`; this is a comparison of four states for every
position of `x`.  The two places where the families need each other:

* `x` lies between the two sites `y` and `z`.  It can rise if both are high and fall if both are
  low.  What this adds to the mixed difference is `skew`.
* `x` is a neighbour of `w`.  It can fall if both neighbours of `w` are high and rise if both are
  low.  What this adds to `skew` is `c * (1 + c)` times a mixed difference.

A direction `d = 1` or `d = -1` is carried along, so that each case is written down once.
-/

@[expose] public section

set_option autoImplicit false

open Finset Function
open scoped Nat

namespace FiniteRangeExclusion.Growth.Exact

variable {V : Type*} [CommRing V] [DecidableEq V]

/-! ### Changing a height -/

omit [CommRing V] in
theorem upd_comm {s t : V} (e : s ≠ t) (v w : ℤ) (f : V → ℤ) :
    update (update f s v) t w = update (update f t w) s v :=
  update_comm e v w f

omit [CommRing V] in
theorem upd_idem (s : V) (v w : ℤ) (f : V → ℤ) : update (update f s v) s w = update f s w :=
  update_idem v w f

omit [CommRing V] in
theorem upd_same {f : V → ℤ} {s : V} {v : ℤ} (e : f s = v) : update f s v = f := by
  subst e
  exact update_eq_self s f

omit [CommRing V] in
theorem upd_pull {x y z : V} (hy : x ≠ y) (hz : x ≠ z) (α β v : ℤ) (h : V → ℤ) :
    update (update (update h y α) z β) x v = update (update (update h x v) y α) z β := by
  rw [upd_comm hz.symm β v (update h y α), upd_comm hy.symm α v h]

omit [CommRing V] in
theorem pair_apply {y z t : V} (hy : t ≠ y) (hz : t ≠ z) (α β : ℤ) (h : V → ℤ) :
    update (update h y α) z β t = h t := by
  rw [update_of_ne hz, update_of_ne hy]

omit [DecidableEq V] in
/-- Two sites are different if their distance is less than seven steps. -/
theorem apart (hL : Long V) {d s t : V} (hd : d = 1 ∨ d = -1) (k : ℕ) (h0 : 0 < k) (h7 : k < 7)
    (e : t - s = k * d) : s ≠ t := by
  rintro rfl
  rw [sub_self] at e
  rcases hd with rfl | rfl
  · rw [mul_one] at e
    exact hL k h0 h7 e.symm
  · rw [mul_neg, mul_one] at e
    exact hL k h0 h7 (neg_eq_zero.1 e.symm)

/-! ### One ring -/

variable {c : ℝ} {u : (V → ℤ) → ℝ}

/-- One ring of the clocks at the site `x`, with their rates. -/
def turn (c : ℝ) (x : V) (u : (V → ℤ) → ℝ) (h : V → ℤ) : ℝ :=
  (1 + c) * u (lift x h) + c * u (drop x h)

theorem turn_move {x d : V} (hd : d = 1 ∨ d = -1) {h : V → ℤ} {e : ℤ} (h1 : h (x - d) = e)
    (h2 : h (x + d) = e) :
    turn c x u h = (1 + c) * u (update h x (e + 1)) + c * u (update h x (e - 1)) := by
  have k : h (x - 1) = e ∧ h (x + 1) = e := by
    rcases hd with rfl | rfl
    · exact ⟨h1, h2⟩
    · rw [sub_neg_eq_add] at h1
      rw [← sub_eq_add_neg] at h2
      exact ⟨h2, h1⟩
  unfold turn lift drop
  rw [if_pos (k.1.trans k.2.symm), if_pos (k.1.trans k.2.symm), k.2]

theorem turn_stay {x d : V} (hd : d = 1 ∨ d = -1) {h : V → ℤ} (h1 : h (x - d) ≠ h (x + d)) :
    turn c x u h = (1 + 2 * c) * u h := by
  have k : h (x - 1) ≠ h (x + 1) := by
    rcases hd with rfl | rfl
    · exact h1
    · rw [sub_neg_eq_add, ← sub_eq_add_neg] at h1
      exact h1.symm
  unfold turn lift drop
  rw [if_neg k, if_neg k]
  ring

/-! ### Both directions -/

omit [CommRing V] in
theorem mixed_symm {y z : V} (hyz : y ≠ z) (h : V → ℤ) (a b : ℤ) (u : (V → ℤ) → ℝ) :
    mixed h y z a b u = mixed h z y b a u := by
  unfold mixed
  rw [upd_comm hyz (a + 1) (b + 1) h, upd_comm hyz (a - 1) (b - 1) h,
    upd_comm hyz (a + 1) (b - 1) h, upd_comm hyz (a - 1) (b + 1) h]
  ring

theorem three_neg (hL : Long V) (h : V → ℤ) (w : V) (ζ η ω : ℤ) :
    three h w (-1) ζ η ω = three h w 1 η ζ ω := by
  have e : w + 1 ≠ w - 1 :=
    (apart hL (Or.inl rfl) 2 (by norm_num) (by norm_num) (by push_cast; ring)).symm
  unfold three
  rw [sub_neg_eq_add, ← sub_eq_add_neg, upd_comm e ζ η h]

theorem skew_neg (hL : Long V) (h : V → ℤ) (w : V) (b : ℤ) :
    skew c h w (-1) b u = skew c h w 1 b u := by
  unfold skew
  rw [three_neg hL, three_neg hL, three_neg hL, three_neg hL]

variable {h : V → ℤ} {w y z d : V} {a b : ℤ}

theorem Valley.mixed_dir (hu : Valley c u) (hd : d = 1 ∨ d = -1) (h0 : z ≠ y) (h1 : z ≠ y + d)
    (h2 : y ≠ z + d) (e1 : h (y - d) = a) (e2 : h (y + d) = a) (e3 : h (z - d) = b)
    (e4 : h (z + d) = b) : 0 ≤ mixed h y z a b u := by
  rcases hd with rfl | rfl
  · exact hu.mixed_nonneg h0 h1 h2 e1 e2 e3 e4
  · rw [sub_neg_eq_add] at e1 e3
    rw [← sub_eq_add_neg] at e2 e4
    exact hu.mixed_nonneg h0 (fun e ↦ h2 (by rw [e]; ring)) (fun e ↦ h1 (by rw [e]; ring))
      e2 e1 e4 e3

theorem Valley.skew_dir (hL : Long V) (hu : Valley c u) (hd : d = 1 ∨ d = -1)
    (e1 : h (w - d - d) = b) (e2 : h (w + d + d) = b) : 0 ≤ skew c h w d b u := by
  rcases hd with rfl | rfl
  · exact hu.skew_nonneg e1 e2
  · rw [sub_neg_eq_add, sub_neg_eq_add] at e1
    rw [← sub_eq_add_neg, ← sub_eq_add_neg] at e2
    rw [skew_neg hL]
    exact hu.skew_nonneg e2 e1

/-! ### The mixed difference after a ring -/

/-- The ring is at one of the two sites. -/
theorem mixed_self (h0 : z ≠ y) (h1 : z ≠ y + 1) (h2 : y ≠ z + 1) (e1 : h (y - 1) = a)
    (e2 : h (y + 1) = a) : 0 ≤ mixed h y z a b (turn c y u) := by
  have p1 : y - 1 ≠ z := fun e ↦ h2 (by rw [← e]; ring)
  by_cases hy : y - 1 = y ∨ y + 1 = y
  · -- the ring of sites has length one; then `y - 1 = y = y + 1` and all sites are equal
    exfalso
    have h3 : (1 : V) = 0 := by
      rcases hy with e | e
      · linear_combination -e
      · linear_combination e
    exact h0 (by linear_combination (z - y) * h3)
  · rw [not_or] at hy
    have m : ∀ α β : ℤ, turn c y u (update (update h y α) z β) =
        (1 + c) * u (update (update h y (a + 1)) z β) +
          c * u (update (update h y (a - 1)) z β) := by
      intro α β
      rw [turn_move (Or.inl rfl) ((pair_apply hy.1 p1 α β h).trans e1)
          ((pair_apply hy.2 h1.symm α β h).trans e2),
        upd_comm h0 β (a + 1) (update h y α), upd_comm h0 β (a - 1) (update h y α),
        upd_idem, upd_idem]
    unfold mixed
    rw [m, m, m, m]
    exact le_of_eq (by ring)

/-- The ring is far from both sites. -/
theorem Valley.mixed_far (hu : Valley c u) (hc : 0 ≤ c) {x : V} (hy : x ≠ y) (hz : x ≠ z)
    (y1 : x ≠ y + 1) (y2 : x ≠ y - 1) (z1 : x ≠ z + 1) (z2 : x ≠ z - 1) (h0 : z ≠ y)
    (h1 : z ≠ y + 1) (h2 : y ≠ z + 1) (e1 : h (y - 1) = a) (e2 : h (y + 1) = a)
    (e3 : h (z - 1) = b) (e4 : h (z + 1) = b) : 0 ≤ mixed h y z a b (turn c x u) := by
  have p1 : x - 1 ≠ y := fun e ↦ y1 (by rw [← e]; ring)
  have p2 : x + 1 ≠ y := fun e ↦ y2 (by rw [← e]; ring)
  have p3 : x - 1 ≠ z := fun e ↦ z1 (by rw [← e]; ring)
  have p4 : x + 1 ≠ z := fun e ↦ z2 (by rw [← e]; ring)
  have hc' : 0 ≤ 1 + c := by linarith
  by_cases e : h (x - 1) = h (x + 1)
  · have m : ∀ α β : ℤ, turn c x u (update (update h y α) z β) =
        (1 + c) * u (update (update (update h x (h (x + 1) + 1)) y α) z β) +
          c * u (update (update (update h x (h (x + 1) - 1)) y α) z β) := by
      intro α β
      rw [turn_move (Or.inl rfl) ((pair_apply p1 p3 α β h).trans e) (pair_apply p2 p4 α β h),
        upd_pull hy hz, upd_pull hy hz]
    have k : ∀ v : ℤ, 0 ≤ mixed (update h x v) y z a b u := fun v ↦
      hu.mixed_nonneg h0 h1 h2 ((update_of_ne y2.symm v h).trans e1)
        ((update_of_ne y1.symm v h).trans e2) ((update_of_ne z2.symm v h).trans e3)
        ((update_of_ne z1.symm v h).trans e4)
    have k1 := mul_nonneg hc' (k (h (x + 1) + 1))
    have k2 := mul_nonneg hc (k (h (x + 1) - 1))
    unfold mixed at k1 k2 ⊢
    rw [m, m, m, m]
    linarith
  · have m : ∀ α β : ℤ, turn c x u (update (update h y α) z β) =
        (1 + 2 * c) * u (update (update h y α) z β) := by
      intro α β
      refine turn_stay (Or.inl rfl) ?_
      rw [pair_apply p1 p3, pair_apply p2 p4]
      exact e
    have k := mul_nonneg (by linarith : 0 ≤ 1 + 2 * c)
      (hu.mixed_nonneg h0 h1 h2 e1 e2 e3 e4)
    unfold mixed at k ⊢
    rw [m, m, m, m]
    linarith

/-- The ring is at a neighbour of one site only. -/
theorem Valley.mixed_near (hL : Long V) (hu : Valley c u) (hc : 0 ≤ c) (hd : d = 1 ∨ d = -1)
    (h0 : z ≠ y) (h1 : z ≠ y + d) (h2 : y ≠ z + d) (h3 : z ≠ y + d + d) (e1 : h (y - d) = a)
    (e2 : h (y + d) = a) (e3 : h (z - d) = b) (e4 : h (z + d) = b) :
    0 ≤ mixed h y z a b (turn c (y + d) u) := by
  have xy : y + d ≠ y := (apart hL hd 1 one_pos (by norm_num) (by push_cast; ring)).symm
  have py : y + d + d ≠ y :=
    (apart hL hd 2 (by norm_num) (by norm_num) (by push_cast; ring)).symm
  have xz : y + d ≠ z + d := fun e ↦ h0 (add_right_cancel e).symm
  have r : y + d - d = y := add_sub_cancel_right y d
  have q1 : z - d ≠ y := fun e ↦ h1 (by rw [← e]; ring)
  have ev1 : ∀ α β : ℤ, update (update h y α) z β (y + d - d) = α := fun α β ↦ by
    rw [r, update_of_ne h0.symm, update_self]
  have ev2 : ∀ α β : ℤ, update (update h y α) z β (y + d + d) = h (y + d + d) := fun α β ↦
    pair_apply py h3.symm α β h
  have hc' : 0 ≤ 1 + c := by linarith
  have m := mul_nonneg (by linarith : 0 ≤ 1 + 2 * c) (hu.mixed_dir hd h0 h1 h2 e1 e2 e3 e4)
  have stay : ∀ α β : ℤ, α ≠ h (y + d + d) → turn c (y + d) u (update (update h y α) z β) =
      (1 + 2 * c) * u (update (update h y α) z β) := fun α β e ↦
    turn_stay hd (by rw [ev1, ev2]; exact e)
  -- the mixed difference at `y + d` and `z`, if `y` is at the height `α` of its other neighbour
  have next : ∀ α : ℤ, h (y + d + d) = α → 0 ≤ mixed (update h y α) (y + d) z α b u := fun α e ↦
    hu.mixed_dir hd h1 h3 xz (by rw [r, update_self]) (by rw [update_of_ne py]; exact e)
      (by rw [update_of_ne q1]; exact e3) (by rw [update_of_ne h2.symm]; exact e4)
  by_cases e : h (y + d + d) = a + 1
  · have f : ∀ β : ℤ, update (update (update h y (a + 1)) (y + d) (a + 1 - 1)) z β =
        update (update h y (a + 1)) z β := fun β ↦ by
      rw [upd_same (f := update h y (a + 1)) (s := y + d)]
      rw [update_of_ne xy, e2]
      ring
    have up : ∀ β : ℤ, turn c (y + d) u (update (update h y (a + 1)) z β) =
        (1 + c) * u (update (update (update h y (a + 1)) (y + d) (a + 1 + 1)) z β) +
          c * u (update (update h y (a + 1)) z β) := fun β ↦ by
      rw [turn_move hd (ev1 _ _) ((ev2 _ _).trans e), upd_comm h1 β (a + 1 + 1),
        upd_comm h1 β (a + 1 - 1), f]
    have dn := fun β : ℤ ↦ stay (a - 1) β (by rw [e]; omega)
    have k := mul_nonneg hc' (next (a + 1) e)
    unfold mixed at k m ⊢
    rw [f, f] at k
    rw [up, up, dn, dn]
    linarith
  by_cases e' : h (y + d + d) = a - 1
  · have f : ∀ β : ℤ, update (update (update h y (a - 1)) (y + d) (a - 1 + 1)) z β =
        update (update h y (a - 1)) z β := fun β ↦ by
      rw [upd_same (f := update h y (a - 1)) (s := y + d)]
      rw [update_of_ne xy, e2]
      ring
    have dn : ∀ β : ℤ, turn c (y + d) u (update (update h y (a - 1)) z β) =
        (1 + c) * u (update (update h y (a - 1)) z β) +
          c * u (update (update (update h y (a - 1)) (y + d) (a - 1 - 1)) z β) := fun β ↦ by
      rw [turn_move hd (ev1 _ _) ((ev2 _ _).trans e'), upd_comm h1 β (a - 1 + 1),
        upd_comm h1 β (a - 1 - 1), f]
    have up := fun β : ℤ ↦ stay (a + 1) β (by rw [e']; omega)
    have k := mul_nonneg hc (next (a - 1) e')
    unfold mixed at k m ⊢
    rw [f, f] at k
    rw [up, up, dn, dn]
    linarith
  · have up := fun β : ℤ ↦ stay (a + 1) β fun i ↦ e i.symm
    have dn := fun β : ℤ ↦ stay (a - 1) β fun i ↦ e' i.symm
    unfold mixed at m ⊢
    rw [up, up, dn, dn]
    linarith

/-- The ring is between the two sites. -/
theorem Valley.mixed_between (hL : Long V) (hu : Valley c u) (hc : 0 ≤ c)
    (hd : d = 1 ∨ d = -1) (e1 : h (y - d) = a) (e2 : h (y + d) = a)
    (e4 : h (y + d + d + d) = a) : 0 ≤ mixed h y (y + d + d) a a (turn c (y + d) u) := by
  have xy : y + d ≠ y := (apart hL hd 1 one_pos (by norm_num) (by push_cast; ring)).symm
  have zx : y + d + d ≠ y + d := (apart hL hd 1 one_pos (by norm_num) (by push_cast; ring)).symm
  have zy : y + d + d ≠ y :=
    (apart hL hd 2 (by norm_num) (by norm_num) (by push_cast; ring)).symm
  have yz : y ≠ y + d + d + d :=
    apart hL hd 3 (by norm_num) (by norm_num) (by push_cast; ring)
  have r : y + d - d = y := add_sub_cancel_right y d
  have r' : y + d + d - d = y + d := add_sub_cancel_right (y + d) d
  have ev1 : ∀ α β : ℤ, update (update h y α) (y + d + d) β (y + d - d) = α := fun α β ↦ by
    rw [r, update_of_ne zy.symm, update_self]
  have ev2 : ∀ α β : ℤ, update (update h y α) (y + d + d) β (y + d + d) = β := fun α β ↦
    update_self _ _ _
  have ev3 : ∀ α β : ℤ, update (update h y α) (y + d + d) β (y + d) = a := fun α β ↦
    (pair_apply xy zx.symm α β h).trans e2
  have t : ∀ ζ η ω : ℤ, three h (y + d) d ζ η ω =
      update (update (update h y ζ) (y + d + d) η) (y + d) ω := fun ζ η ω ↦ by
    unfold three
    rw [r]
  have q := hu.skew_dir (h := h) (w := y + d) (b := a) hL hd (by rw [r]; exact e1) e4
  have m := mul_nonneg (by linarith : 0 ≤ 1 + 2 * c)
    (hu.mixed_dir hd zy zx yz e1 e2 (by rw [r']; exact e2) e4)
  have s1 : update (update (update h y (a + 1)) (y + d + d) (a + 1)) (y + d) (a + 1 - 1) =
      update (update h y (a + 1)) (y + d + d) (a + 1) :=
    upd_same (by rw [ev3]; ring)
  have s2 : update (update (update h y (a - 1)) (y + d + d) (a - 1)) (y + d) (a - 1 + 1) =
      update (update h y (a - 1)) (y + d + d) (a - 1) :=
    upd_same (by rw [ev3]; ring)
  have t1 := turn_move (c := c) (u := u) hd (ev1 (a + 1) (a + 1)) (ev2 (a + 1) (a + 1))
  have t2 := turn_move (c := c) (u := u) hd (ev1 (a - 1) (a - 1)) (ev2 (a - 1) (a - 1))
  have t3 : turn c (y + d) u (update (update h y (a + 1)) (y + d + d) (a - 1)) = _ :=
    turn_stay hd (by rw [ev1, ev2]; omega)
  have t4 : turn c (y + d) u (update (update h y (a - 1)) (y + d + d) (a + 1)) = _ :=
    turn_stay hd (by rw [ev1, ev2]; omega)
  unfold skew at q
  rw [t, t, t, t, s1, s2] at q
  unfold mixed at m ⊢
  rw [t1, t2, t3, t4, s1, s2]
  linarith

/-- The ring is at a neighbour of `y`. -/
theorem Valley.mixed_side (hL : Long V) (hu : Valley c u) (hc : 0 ≤ c) (hd : d = 1 ∨ d = -1)
    (h0 : z ≠ y) (h1 : z ≠ y + d) (h2 : y ≠ z + d) (e1 : h (y - d) = a) (e2 : h (y + d) = a)
    (e3 : h (z - d) = b) (e4 : h (z + d) = b) : 0 ≤ mixed h y z a b (turn c (y + d) u) := by
  by_cases h3 : z = y + d + d
  · subst h3
    rw [add_sub_cancel_right, e2] at e3
    subst e3
    exact hu.mixed_between hL hc hd e1 e2 e4
  · exact hu.mixed_near hL hc hd h0 h1 h2 h3 e1 e2 e3 e4

theorem Valley.mixed_turn (hL : Long V) (hu : Valley c u) (hc : 0 ≤ c) (x : V) (h0 : z ≠ y)
    (h1 : z ≠ y + 1) (h2 : y ≠ z + 1) (e1 : h (y - 1) = a) (e2 : h (y + 1) = a)
    (e3 : h (z - 1) = b) (e4 : h (z + 1) = b) : 0 ≤ mixed h y z a b (turn c x u) := by
  have m1 : z ≠ y + -1 := fun e ↦ h2 (by rw [e]; ring)
  have m2 : y ≠ z + -1 := fun e ↦ h1 (by rw [e]; ring)
  have f1 : h (y - -1) = a := by rw [sub_neg_eq_add]; exact e2
  have f2 : h (y + -1) = a := by rw [← sub_eq_add_neg]; exact e1
  have f3 : h (z - -1) = b := by rw [sub_neg_eq_add]; exact e4
  have f4 : h (z + -1) = b := by rw [← sub_eq_add_neg]; exact e3
  by_cases hy : x = y
  · rw [hy]
    exact mixed_self h0 h1 h2 e1 e2
  by_cases hz : x = z
  · rw [hz, mixed_symm h0.symm]
    exact mixed_self h0.symm h2 h1 e3 e4
  by_cases y1 : x = y + 1
  · rw [y1]
    exact hu.mixed_side hL hc (Or.inl rfl) h0 h1 h2 e1 e2 e3 e4
  by_cases y2 : x = y - 1
  · rw [y2, sub_eq_add_neg]
    exact hu.mixed_side hL hc (Or.inr rfl) h0 m1 m2 f1 f2 f3 f4
  by_cases z1 : x = z + 1
  · rw [z1, mixed_symm h0.symm]
    exact hu.mixed_side hL hc (Or.inl rfl) h0.symm h2 h1 e3 e4 e1 e2
  by_cases z2 : x = z - 1
  · rw [z2, sub_eq_add_neg, mixed_symm h0.symm]
    exact hu.mixed_side hL hc (Or.inr rfl) h0.symm m2 m1 f3 f4 f1 f2
  exact hu.mixed_far hc hy hz y1 y2 z1 z2 h0 h1 h2 e1 e2 e3 e4

/-! ### The skew difference after a ring -/

theorem three_mid (h : V → ℤ) (w d : V) (ζ η ω : ℤ) : three h w d ζ η ω w = ω :=
  update_self _ _ _

theorem three_right (hL : Long V) (hd : d = 1 ∨ d = -1) (h : V → ℤ) (w : V) (ζ η ω : ℤ) :
    three h w d ζ η ω (w + d) = η := by
  have e : w + d ≠ w := (apart hL hd 1 one_pos (by norm_num) (by push_cast; ring)).symm
  unfold three
  rw [update_of_ne e, update_self]

theorem three_left (hL : Long V) (hd : d = 1 ∨ d = -1) (h : V → ℤ) (w : V) (ζ η ω : ℤ) :
    three h w d ζ η ω (w - d) = ζ := by
  have e : w - d ≠ w := apart hL hd 1 one_pos (by norm_num) (by push_cast; ring)
  have e' : w - d ≠ w + d := apart hL hd 2 (by norm_num) (by norm_num) (by push_cast; ring)
  unfold three
  rw [update_of_ne e, update_of_ne e', update_self]

theorem three_apply {t : V} (h1 : t ≠ w - d) (h2 : t ≠ w + d) (h3 : t ≠ w) (h : V → ℤ)
    (ζ η ω : ℤ) : three h w d ζ η ω t = h t := by
  unfold three
  rw [update_of_ne h3, update_of_ne h2, update_of_ne h1]

/-- The ring is at the site itself. -/
theorem skew_self (hL : Long V) : 0 ≤ skew c h w 1 b (turn c w u) := by
  have m : ∀ ζ ω : ℤ, turn c w u (three h w 1 ζ ζ ω) =
      (1 + c) * u (three h w 1 ζ ζ (ζ + 1)) + c * u (three h w 1 ζ ζ (ζ - 1)) := by
    intro ζ ω
    rw [turn_move (Or.inl rfl) (three_left hL (Or.inl rfl) h w ζ ζ ω)
      (three_right hL (Or.inl rfl) h w ζ ζ ω)]
    unfold three
    rw [upd_idem, upd_idem]
  unfold skew
  rw [m (b + 1) (b + 1 + 1), m (b + 1) (b + 1 - 1), m (b - 1) (b - 1 + 1), m (b - 1) (b - 1 - 1)]
  exact le_of_eq (by ring)

/-- The ring is at a neighbour. -/
theorem Valley.skew_next (hL : Long V) (hu : Valley c u) (hc : 0 ≤ c) (hd : d = 1 ∨ d = -1)
    (e1 : h (w - d - d) = b) (e2 : h (w + d + d) = b) :
    0 ≤ skew c h w d b (turn c (w + d) u) := by
  have n1 : w ≠ w + d := apart hL hd 1 one_pos (by norm_num) (by push_cast; ring)
  have n2 : w + d + d ≠ w :=
    (apart hL hd 2 (by norm_num) (by norm_num) (by push_cast; ring)).symm
  have n3 : w + d + d ≠ w + d := (apart hL hd 1 one_pos (by norm_num) (by push_cast; ring)).symm
  have n4 : w - d ≠ w + d + d :=
    apart hL hd 3 (by norm_num) (by norm_num) (by push_cast; ring)
  have n5 : w - d ≠ w := apart hL hd 1 one_pos (by norm_num) (by push_cast; ring)
  have n6 : w - d ≠ w + d := apart hL hd 2 (by norm_num) (by norm_num) (by push_cast; ring)
  have n7 : w - d - d ≠ w := apart hL hd 2 (by norm_num) (by norm_num) (by push_cast; ring)
  have r1 : w + d - d = w := add_sub_cancel_right w d
  have r2 : w - d + d = w := sub_add_cancel w d
  have i1 : b + 1 - 1 = b := by ring
  have i2 : b - 1 + 1 = b := by ring
  have ev1 : ∀ ζ η ω : ℤ, three h w d ζ η ω (w + d - d) = ω := fun ζ η ω ↦ by
    rw [r1]
    exact three_mid h w d ζ η ω
  have ev2 : ∀ ζ η ω : ℤ, three h w d ζ η ω (w + d + d) = b := fun ζ η ω ↦
    (three_apply n4.symm n3 n2 h ζ η ω).trans e2
  have put : ∀ ζ η ω v : ℤ, update (three h w d ζ η ω) (w + d) v = three h w d ζ v ω := by
    intro ζ η ω v
    unfold three
    rw [upd_comm n1 ω v, upd_idem]
  have mv : ∀ ζ η : ℤ, turn c (w + d) u (three h w d ζ η b) =
      (1 + c) * u (three h w d ζ (b + 1) b) + c * u (three h w d ζ (b - 1) b) := by
    intro ζ η
    rw [turn_move hd (ev1 ζ η b) (ev2 ζ η b), put, put]
  have st : ∀ ζ η ω : ℤ, ω ≠ b → turn c (w + d) u (three h w d ζ η ω) =
      (1 + 2 * c) * u (three h w d ζ η ω) := fun ζ η ω e ↦
    turn_stay hd (by rw [ev1, ev2]; exact e)
  have t1 := st (b + 1) (b + 1) (b + 1 + 1) (by omega)
  have t4 := st (b - 1) (b - 1) (b - 1 - 1) (by omega)
  have s : ∀ ζ η : ℤ, update (update (update h w b) (w - d) ζ) (w + d) η = three h w d ζ η b := by
    intro ζ η
    unfold three
    rw [upd_pull n5.symm n1]
  have k := hu.mixed_dir (h := update h w b) (y := w - d) (z := w + d) (a := b) (b := b) hd
    n6.symm (by rw [r2]; exact n1.symm) n4 (by rw [update_of_ne n7]; exact e1)
    (by rw [r2, update_self]) (by rw [r1, update_self]) (by rw [update_of_ne n2]; exact e2)
  have q := hu.skew_dir hL hd e1 e2
  unfold mixed at k
  rw [s, s, s, s] at k
  unfold skew at q ⊢
  rw [i1, i2] at q ⊢
  rw [t1, mv, mv, t4]
  have k' := mul_nonneg (mul_nonneg hc (by linarith : 0 ≤ 1 + c)) k
  have q' := mul_nonneg (by linarith : 0 ≤ 1 + 2 * c) q
  linarith

/-- The ring is at the second neighbour. -/
theorem Valley.skew_second (hL : Long V) (hu : Valley c u) (hc : 0 ≤ c) (hd : d = 1 ∨ d = -1)
    (e1 : h (w - d - d) = b) (e2 : h (w + d + d) = b) :
    0 ≤ skew c h w d b (turn c (w + d + d) u) := by
  have n2 : w + d + d ≠ w :=
    (apart hL hd 2 (by norm_num) (by norm_num) (by push_cast; ring)).symm
  have n3 : w + d + d ≠ w + d := (apart hL hd 1 one_pos (by norm_num) (by push_cast; ring)).symm
  have n4 : w + d + d ≠ w - d :=
    (apart hL hd 3 (by norm_num) (by norm_num) (by push_cast; ring)).symm
  have n6 : w - d ≠ w + d := apart hL hd 2 (by norm_num) (by norm_num) (by push_cast; ring)
  have p1 : w ≠ w + d + d + d := apart hL hd 3 (by norm_num) (by norm_num) (by push_cast; ring)
  have p2 : w + d + d + d ≠ w + d :=
    (apart hL hd 2 (by norm_num) (by norm_num) (by push_cast; ring)).symm
  have p3 : w + d + d + d ≠ w - d :=
    (apart hL hd 4 (by norm_num) (by norm_num) (by push_cast; ring)).symm
  have r : w + d + d - d = w + d := add_sub_cancel_right (w + d) d
  have ev1 : ∀ ζ η ω : ℤ, three h w d ζ η ω (w + d + d - d) = η := fun ζ η ω ↦ by
    rw [r]
    exact three_right hL hd h w ζ η ω
  have ev2 : ∀ ζ η ω : ℤ, three h w d ζ η ω (w + d + d + d) = h (w + d + d + d) := fun ζ η ω ↦
    three_apply p3 p2 p1.symm h ζ η ω
  have ev3 : ∀ ζ η ω : ℤ, three h w d ζ η ω (w + d + d) = b := fun ζ η ω ↦
    (three_apply n4 n3 n2 h ζ η ω).trans e2
  have st : ∀ ζ η ω : ℤ, η ≠ h (w + d + d + d) → turn c (w + d + d) u (three h w d ζ η ω) =
      (1 + 2 * c) * u (three h w d ζ η ω) := fun ζ η ω e ↦
    turn_stay hd (by rw [ev1, ev2]; exact e)
  -- the mixed difference at `w` and `w + d + d` between neighbours that are all at the height `ζ`
  have next : ∀ ζ : ℤ, h (w + d + d + d) = ζ →
      0 ≤ u (update (three h w d ζ ζ (ζ + 1)) (w + d + d) (ζ + 1)) +
          u (update (three h w d ζ ζ (ζ - 1)) (w + d + d) (ζ - 1)) -
        (u (update (three h w d ζ ζ (ζ + 1)) (w + d + d) (ζ - 1)) +
          u (update (three h w d ζ ζ (ζ - 1)) (w + d + d) (ζ + 1))) := fun ζ e ↦
    hu.mixed_dir (h := update (update h (w - d) ζ) (w + d) ζ) (y := w) (z := w + d + d) (a := ζ)
      (b := ζ) hd n2 n3 p1 (by rw [update_of_ne n6, update_self]) (update_self _ _ _)
      (by rw [r, update_self]) (by rw [update_of_ne p2, update_of_ne p3]; exact e)
  have hc' : 0 ≤ 1 + c := by linarith
  have q := mul_nonneg (by linarith : 0 ≤ 1 + 2 * c) (hu.skew_dir hL hd e1 e2)
  by_cases e : h (w + d + d + d) = b + 1
  · have f : ∀ ω : ℤ, update (three h w d (b + 1) (b + 1) ω) (w + d + d) (b + 1 - 1) =
        three h w d (b + 1) (b + 1) ω := fun ω ↦ upd_same (by rw [ev3]; ring)
    have mv : ∀ ω : ℤ, turn c (w + d + d) u (three h w d (b + 1) (b + 1) ω) =
        (1 + c) * u (update (three h w d (b + 1) (b + 1) ω) (w + d + d) (b + 1 + 1)) +
          c * u (three h w d (b + 1) (b + 1) ω) := fun ω ↦ by
      rw [turn_move hd (ev1 _ _ _) ((ev2 _ _ _).trans e), f]
    have k := mul_nonneg (mul_nonneg hc' hc') (next (b + 1) e)
    rw [f, f] at k
    unfold skew at q ⊢
    rw [mv, mv, st (b - 1) (b - 1) _ (by rw [e]; omega), st (b - 1) (b - 1) _ (by rw [e]; omega)]
    linarith
  by_cases e' : h (w + d + d + d) = b - 1
  · have f : ∀ ω : ℤ, update (three h w d (b - 1) (b - 1) ω) (w + d + d) (b - 1 + 1) =
        three h w d (b - 1) (b - 1) ω := fun ω ↦ upd_same (by rw [ev3]; ring)
    have mv : ∀ ω : ℤ, turn c (w + d + d) u (three h w d (b - 1) (b - 1) ω) =
        (1 + c) * u (three h w d (b - 1) (b - 1) ω) +
          c * u (update (three h w d (b - 1) (b - 1) ω) (w + d + d) (b - 1 - 1)) := fun ω ↦ by
      rw [turn_move hd (ev1 _ _ _) ((ev2 _ _ _).trans e'), f]
    have k := mul_nonneg (mul_nonneg hc hc) (next (b - 1) e')
    rw [f, f] at k
    unfold skew at q ⊢
    rw [mv, mv, st (b + 1) (b + 1) _ (by rw [e']; omega), st (b + 1) (b + 1) _ (by rw [e']; omega)]
    linarith
  · unfold skew at q ⊢
    rw [st (b + 1) (b + 1) _ fun i ↦ e i.symm, st (b + 1) (b + 1) _ fun i ↦ e i.symm,
      st (b - 1) (b - 1) _ fun i ↦ e' i.symm, st (b - 1) (b - 1) _ fun i ↦ e' i.symm]
    linarith

/-- The ring is farther away. -/
theorem Valley.skew_far (hu : Valley c u) (hc : 0 ≤ c) {x : V} (h0 : x ≠ w) (h1 : x ≠ w + 1)
    (h2 : x ≠ w - 1) (h3 : x ≠ w + 1 + 1) (h4 : x ≠ w - 1 - 1) (e1 : h (w - 1 - 1) = b)
    (e2 : h (w + 1 + 1) = b) : 0 ≤ skew c h w 1 b (turn c x u) := by
  have ev1 : ∀ ζ η ω : ℤ, three h w 1 ζ η ω (x - 1) = h (x - 1) := fun ζ η ω ↦
    three_apply (fun e ↦ h0 (by linear_combination e)) (fun e ↦ h3 (by linear_combination e))
      (fun e ↦ h1 (by linear_combination e)) h ζ η ω
  have ev2 : ∀ ζ η ω : ℤ, three h w 1 ζ η ω (x + 1) = h (x + 1) := fun ζ η ω ↦
    three_apply (fun e ↦ h4 (by linear_combination e)) (fun e ↦ h0 (by linear_combination e))
      (fun e ↦ h2 (by linear_combination e)) h ζ η ω
  have hc' : 0 ≤ 1 + c := by linarith
  by_cases e : h (x - 1) = h (x + 1)
  · have m : ∀ ζ η ω : ℤ, turn c x u (three h w 1 ζ η ω) =
        (1 + c) * u (three (update h x (h (x + 1) + 1)) w 1 ζ η ω) +
          c * u (three (update h x (h (x + 1) - 1)) w 1 ζ η ω) := by
      intro ζ η ω
      have s : ∀ v : ℤ, update (three h w 1 ζ η ω) x v = three (update h x v) w 1 ζ η ω := by
        intro v
        unfold three
        rw [upd_comm h0.symm ω v, upd_pull h2 h1]
      rw [turn_move (Or.inl rfl) ((ev1 ζ η ω).trans e) (ev2 ζ η ω), s, s]
    have k : ∀ v : ℤ, 0 ≤ skew c (update h x v) w 1 b u := fun v ↦
      hu.skew_nonneg ((update_of_ne h4.symm v h).trans e1) ((update_of_ne h3.symm v h).trans e2)
    have k1 := mul_nonneg hc' (k (h (x + 1) + 1))
    have k2 := mul_nonneg hc (k (h (x + 1) - 1))
    unfold skew at k1 k2 ⊢
    rw [m, m, m, m]
    linarith
  · have m : ∀ ζ η ω : ℤ, turn c x u (three h w 1 ζ η ω) = (1 + 2 * c) * u (three h w 1 ζ η ω) :=
      fun ζ η ω ↦ turn_stay (Or.inl rfl) (by rw [ev1, ev2]; exact e)
    have k := mul_nonneg (by linarith : 0 ≤ 1 + 2 * c) (hu.skew_nonneg e1 e2)
    unfold skew at k ⊢
    rw [m, m, m, m]
    linarith

theorem Valley.skew_turn (hL : Long V) (hu : Valley c u) (hc : 0 ≤ c) (x : V)
    (e1 : h (w - 1 - 1) = b) (e2 : h (w + 1 + 1) = b) : 0 ≤ skew c h w 1 b (turn c x u) := by
  have f1 : h (w - -1 - -1) = b := by
    rw [sub_neg_eq_add, sub_neg_eq_add]
    exact e2
  have f2 : h (w + -1 + -1) = b := by
    rw [← sub_eq_add_neg, ← sub_eq_add_neg]
    exact e1
  by_cases h0 : x = w
  · rw [h0]
    exact skew_self hL
  by_cases h1 : x = w + 1
  · rw [h1]
    exact hu.skew_next hL hc (Or.inl rfl) e1 e2
  by_cases h2 : x = w - 1
  · rw [h2, sub_eq_add_neg, ← skew_neg hL]
    exact hu.skew_next hL hc (Or.inr rfl) f1 f2
  by_cases h3 : x = w + 1 + 1
  · rw [h3]
    exact hu.skew_second hL hc (Or.inl rfl) e1 e2
  by_cases h4 : x = w - 1 - 1
  · rw [h4, sub_eq_add_neg, sub_eq_add_neg, ← skew_neg hL]
    exact hu.skew_second hL hc (Or.inr rfl) f1 f2
  exact hu.skew_far hc h0 h1 h2 h3 h4 e1 e2

/-- **One ring keeps both families.** -/
theorem Valley.after_turn (hL : Long V) (hu : Valley c u) (hc : 0 ≤ c) (x : V) :
    Valley c (turn c x u) where
  mixed_nonneg _ _ _ _ _ h0 h1 h2 e1 e2 e3 e4 := hu.mixed_turn hL hc x h0 h1 h2 e1 e2 e3 e4
  skew_nonneg _ _ _ e1 e2 := hu.skew_turn hL hc x e1 e2

/-! ### All rings -/

variable {J : Type*} [Fintype J] {site : J → V}

theorem once_exclusionOn (site : J → V) (c : ℝ) (u : (V → ℤ) → ℝ) (h : V → ℤ) :
    (exclusionOn site c).once u h = ∑ i, turn c (site i) u h := by
  rw [Rings.once_apply, Fintype.sum_sum_type, ← sum_add_distrib]
  rfl

theorem Valley.once (hL : Long V) (hu : Valley c u) (hc : 0 ≤ c) :
    Valley c ((exclusionOn site c).once u) where
  mixed_nonneg h y z a b h0 h1 h2 e1 e2 e3 e4 := by
    have k := sum_nonneg fun i (_ : i ∈ (univ : Finset J)) ↦
      hu.mixed_turn hL hc (site i) h0 h1 h2 e1 e2 e3 e4
    unfold mixed at k ⊢
    rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib] at k
    rw [once_exclusionOn, once_exclusionOn, once_exclusionOn, once_exclusionOn]
    exact k
  skew_nonneg h w b e1 e2 := by
    have k := sum_nonneg fun i (_ : i ∈ (univ : Finset J)) ↦ hu.skew_turn hL hc (site i) e1 e2
    unfold skew at k ⊢
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, sum_sub_distrib] at k
    rw [once_exclusionOn, once_exclusionOn, once_exclusionOn, once_exclusionOn]
    exact k

theorem Valley.once_pow (hL : Long V) (hu : Valley c u) (hc : 0 ≤ c) (n : ℕ) :
    Valley c (((exclusionOn site c).once ^ n) u) := by
  induction n with
  | zero => rwa [pow_zero, Module.End.one_apply]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact ih.once hL hc

/-- See `StaysValley`. -/
theorem staysValley : StaysValley := by
  intro V J _ _ _ site c t u hL hc ht hT hu
  have s := fun h ↦ Rings.hasSum_semi_once hT t h
  have p : ∀ n : ℕ, 0 ≤ Real.exp (-(t * (exclusionOn site c).total)) * (t ^ n / (n ! : ℝ)) :=
    fun n ↦ by positivity
  constructor
  · intro h y z a b h0 h1 h2 e1 e2 e3 e4
    refine hasSum_le (fun n ↦ ?_) hasSum_zero
      (((s (update (update h y (a + 1)) z (b + 1))).add
        (s (update (update h y (a - 1)) z (b - 1)))).sub
        ((s (update (update h y (a + 1)) z (b - 1))).add
          (s (update (update h y (a - 1)) z (b + 1)))))
    have k := mul_nonneg (p n) ((hu.once_pow (site := site) hL hc n).mixed_nonneg
      h0 h1 h2 e1 e2 e3 e4)
    unfold mixed at k
    refine k.trans (le_of_eq ?_)
    ring
  · intro h w b e1 e2
    refine hasSum_le (fun n ↦ ?_) hasSum_zero
      ((((s (three h w 1 (b + 1) (b + 1) (b + 1 + 1))).sub
        (s (three h w 1 (b + 1) (b + 1) (b + 1 - 1)))).mul_left (1 + c)).sub
        (((s (three h w 1 (b - 1) (b - 1) (b - 1 + 1))).sub
          (s (three h w 1 (b - 1) (b - 1) (b - 1 - 1)))).mul_left c))
    have k := mul_nonneg (p n) ((hu.once_pow (site := site) hL hc n).skew_nonneg e1 e2)
    unfold skew at k
    refine k.trans (le_of_eq ?_)
    ring

/-! ### The height -/

/-- A function of the height at one site.  Its increments may shrink, but not too fast. -/
theorem valley_site {f : ℤ → ℝ}
    (hf : ∀ b, c * (f b - f (b - 2)) ≤ (1 + c) * (f (b + 2) - f b)) (x : V) :
    Valley c fun h : V → ℤ ↦ f (h x) where
  mixed_nonneg h y z a b h0 _ _ _ _ _ _ := by
    unfold mixed
    by_cases hz : x = z
    · subst hz
      simp only [update_self]
      exact le_of_eq (by ring)
    · by_cases hy : x = y
      · subst hy
        simp only [update_of_ne h0.symm, update_self]
        exact le_of_eq (by ring)
      · simp only [update_of_ne hz, update_of_ne hy]
        exact le_of_eq (by ring)
  skew_nonneg h w b _ _ := by
    unfold skew
    by_cases h0 : x = w
    · subst h0
      simp only [three_mid]
      have e1 : b + 1 + 1 = b + 2 := by ring
      have e2 : b + 1 - 1 = b := by ring
      have e3 : b - 1 + 1 = b := by ring
      have e4 : b - 1 - 1 = b - 2 := by ring
      rw [e1, e2, e3, e4]
      exact sub_nonneg.2 (hf b)
    · have k : ∀ ζ η ω ω' : ℤ, three h w 1 ζ η ω x = three h w 1 ζ η ω' x := fun ζ η ω ω' ↦ by
        unfold three
        rw [update_of_ne h0, update_of_ne h0]
      simp only [k (b + 1) (b + 1) (b + 1 + 1) (b + 1 - 1),
        k (b - 1) (b - 1) (b - 1 + 1) (b - 1 - 1)]
      exact le_of_eq (by ring)

theorem valley_height (x : V) : Valley c fun h : V → ℤ ↦ (h x : ℝ) :=
  valley_site (f := fun u ↦ (u : ℝ)) (fun b ↦ by
    push_cast
    linarith) x

/-- After `n` rings the height at a site has grown by at most `n` beyond a bound that depends on the
start. -/
theorem tame_height (site : J → V) (c : ℝ) (x : V) :
    (exclusionOn site c).Tame fun h ↦ (h x : ℝ) := by
  intro h
  obtain ⟨S, hS⟩ : ∃ S : Finset V, S = insert x (univ.image site ∪ univ.image fun i ↦ site i + 1) :=
    ⟨_, rfl⟩
  have h1 : ∀ i, site i + 1 ∈ S := fun i ↦ by
    rw [hS]
    exact mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
  have hx : x ∈ S := by
    rw [hS]
    exact mem_insert_self _ _
  have key : ∀ l : List (J ⊕ J), ∀ s ∈ S,
      |(exclusionOn site c).run h l s| ≤ ∑ r ∈ S, |h r| + l.length := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro s hs
      change |h s| ≤ _
      have k := single_le_sum (f := fun r ↦ |h r|) (fun r _ ↦ abs_nonneg _) hs
      simpa using k
    | append_singleton l i ih =>
      intro s hs
      rw [Rings.run_concat, List.length_append, List.length_singleton]
      have k := ih s hs
      push_cast
      have move : ∀ (j : J) (v : ℤ), (v = 1 ∨ v = -1) →
          |(if (exclusionOn site c).run h l (site j - 1) = (exclusionOn site c).run h l (site j + 1)
            then update ((exclusionOn site c).run h l) (site j)
              ((exclusionOn site c).run h l (site j + 1) + v)
            else (exclusionOn site c).run h l) s| ≤ ∑ r ∈ S, |h r| + (l.length + 1) := by
        intro j v hv
        split_ifs
        · by_cases hj : s = site j
          · rw [hj, update_self]
            have k2 := abs_le.1 (ih _ (h1 j))
            exact abs_le.2 (by rcases hv with rfl | rfl <;> constructor <;> linarith [k2.1, k2.2])
          · rw [update_of_ne hj]
            linarith
        · linarith
      rcases i with j | j
      · exact move j 1 (Or.inl rfl)
      · exact move j (-1) (Or.inr rfl)
  have hM : (0 : ℝ) ≤ ∑ r ∈ S, |(h r : ℝ)| := sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨∑ r ∈ S, |(h r : ℝ)| + 1, 2, by linarith, by norm_num, fun l ↦ ?_⟩
  have k : |(((exclusionOn site c).run h l x : ℤ) : ℝ)| ≤ ∑ r ∈ S, |(h r : ℝ)| + l.length := by
    exact_mod_cast key l x hx
  have p : (l.length : ℝ) + 1 ≤ 2 ^ l.length := by
    exact_mod_cast Nat.lt_two_pow_self (n := l.length)
  have p1 : (1 : ℝ) ≤ 2 ^ l.length := one_le_pow₀ (by norm_num)
  refine k.trans ?_
  nlinarith [mul_nonneg hM (sub_nonneg.2 p1)]

/-- See `MeanHeightValley`. -/
theorem meanHeightValley : MeanHeightValley := by
  intro V J _ _ _ site c t x hL hc ht
  exact staysValley site hL hc ht (tame_height site c x) (valley_height x)

end FiniteRangeExclusion.Growth.Exact
