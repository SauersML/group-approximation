/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Exact.Valley

/-!
# Raising a site never lowers the mean height

`Rises u`: if `w` lies between two sites of the same height, then `u` is at least as large with `w`
above them as with `w` below them.  The exclusion process keeps this for every asymmetry
(`rises_semi`), so it holds for the mean height at a site (`meanHeight_rises`).  It is the order of
the process, in the form that is needed next to `Valley`.
-/

@[expose] public section

set_option autoImplicit false

open Finset Function
open scoped Nat

namespace FiniteRangeExclusion.Growth.Exact

variable {V : Type*} [CommRing V] [DecidableEq V] {c : ℝ} {u : (V → ℤ) → ℝ} {h : V → ℤ} {w x d : V}
  {b : ℤ}

/-- A site between two neighbours of the same height raises `u` if it changes from a minimum to a
maximum. -/
def Rises (u : (V → ℤ) → ℝ) : Prop :=
  ∀ ⦃h : V → ℤ⦄ ⦃w : V⦄ ⦃b : ℤ⦄, h (w - 1) = b → h (w + 1) = b →
    u (update h w (b - 1)) ≤ u (update h w (b + 1))

theorem Rises.dir (hu : Rises u) (hd : d = 1 ∨ d = -1) (e1 : h (w - d) = b) (e2 : h (w + d) = b) :
    u (update h w (b - 1)) ≤ u (update h w (b + 1)) := by
  rcases hd with rfl | rfl
  · exact hu e1 e2
  · rw [sub_neg_eq_add] at e1
    rw [← sub_eq_add_neg] at e2
    exact hu e2 e1

/-- The ring is at the site itself. -/
theorem rises_self (hL : Long V) (e1 : h (w - 1) = b) (e2 : h (w + 1) = b) :
    turn c w u (update h w (b - 1)) ≤ turn c w u (update h w (b + 1)) := by
  have n1 : w - 1 ≠ w := apart hL (Or.inl rfl) 1 one_pos (by norm_num) (by push_cast; ring)
  have n2 : w + 1 ≠ w := (apart hL (Or.inl rfl) 1 one_pos (by norm_num) (by push_cast; ring)).symm
  have m : ∀ v : ℤ, turn c w u (update h w v) =
      (1 + c) * u (update h w (b + 1)) + c * u (update h w (b - 1)) := fun v ↦ by
    rw [turn_move (Or.inl rfl) ((update_of_ne n1 v h).trans e1) ((update_of_ne n2 v h).trans e2),
      upd_idem, upd_idem]
  rw [m, m]

/-- The ring is at a neighbour. -/
theorem Rises.next (hL : Long V) (hu : Rises u) (hc : 0 ≤ c) (hd : d = 1 ∨ d = -1)
    (e1 : h (w - d) = b) (e2 : h (w + d) = b) :
    turn c (w + d) u (update h w (b - 1)) ≤ turn c (w + d) u (update h w (b + 1)) := by
  have n1 : w + d ≠ w := (apart hL hd 1 one_pos (by norm_num) (by push_cast; ring)).symm
  have n2 : w + d + d ≠ w :=
    (apart hL hd 2 (by norm_num) (by norm_num) (by push_cast; ring)).symm
  have r : w + d - d = w := add_sub_cancel_right w d
  have ev1 : ∀ v : ℤ, update h w v (w + d - d) = v := fun v ↦ by rw [r, update_self]
  have ev2 : ∀ v : ℤ, update h w v (w + d + d) = h (w + d + d) := fun v ↦ update_of_ne n2 v h
  have f : ∀ v : ℤ, update (update h w v) (w + d) b = update h w v := fun v ↦
    upd_same ((update_of_ne n1 v h).trans e2)
  have st : ∀ v : ℤ, v ≠ h (w + d + d) →
      turn c (w + d) u (update h w v) = (1 + 2 * c) * u (update h w v) := fun v e ↦
    turn_stay hd (by rw [ev1, ev2]; exact e)
  have m := mul_le_mul_of_nonneg_left (hu.dir hd e1 e2) (by linarith : 0 ≤ 1 + 2 * c)
  -- the inequality at the site `w + d`, if `w` is at the height `v` of its other neighbour
  have k : ∀ v : ℤ, h (w + d + d) = v → u (update (update h w v) (w + d) (v - 1)) ≤
      u (update (update h w v) (w + d) (v + 1)) := fun v e ↦
    hu.dir hd (ev1 v) ((ev2 v).trans e)
  by_cases e : h (w + d + d) = b + 1
  · have k1 := mul_le_mul_of_nonneg_left (k (b + 1) e) (by linarith : 0 ≤ 1 + c)
    have i : b + 1 - 1 = b := by ring
    rw [i, f] at k1
    rw [st (b - 1) (by rw [e]; omega), turn_move hd (ev1 (b + 1)) ((ev2 (b + 1)).trans e), i, f]
    linarith
  by_cases e' : h (w + d + d) = b - 1
  · have k1 := mul_le_mul_of_nonneg_left (k (b - 1) e') hc
    have i : b - 1 + 1 = b := by ring
    rw [i, f] at k1
    rw [st (b + 1) (by rw [e']; omega), turn_move hd (ev1 (b - 1)) ((ev2 (b - 1)).trans e'), i, f]
    linarith
  · rw [st (b - 1) fun i ↦ e' i.symm, st (b + 1) fun i ↦ e i.symm]
    exact m

/-- The ring is farther away. -/
theorem Rises.far (hu : Rises u) (hc : 0 ≤ c) (h0 : x ≠ w) (h1 : x ≠ w + 1) (h2 : x ≠ w - 1)
    (e1 : h (w - 1) = b) (e2 : h (w + 1) = b) :
    turn c x u (update h w (b - 1)) ≤ turn c x u (update h w (b + 1)) := by
  have p1 : x - 1 ≠ w := fun e ↦ h1 (by rw [← e]; ring)
  have p2 : x + 1 ≠ w := fun e ↦ h2 (by rw [← e]; ring)
  have ev1 : ∀ v : ℤ, update h w v (x - 1) = h (x - 1) := fun v ↦ update_of_ne p1 v h
  have ev2 : ∀ v : ℤ, update h w v (x + 1) = h (x + 1) := fun v ↦ update_of_ne p2 v h
  by_cases e : h (x - 1) = h (x + 1)
  · have m : ∀ v : ℤ, turn c x u (update h w v) =
        (1 + c) * u (update (update h x (h (x + 1) + 1)) w v) +
          c * u (update (update h x (h (x + 1) - 1)) w v) := fun v ↦ by
      rw [turn_move (Or.inl rfl) ((ev1 v).trans e) (ev2 v), upd_comm h0.symm v (h (x + 1) + 1) h,
        upd_comm h0.symm v (h (x + 1) - 1) h]
    have k : ∀ v : ℤ, u (update (update h x v) w (b - 1)) ≤ u (update (update h x v) w (b + 1)) :=
      fun v ↦ hu ((update_of_ne h2.symm v h).trans e1) ((update_of_ne h1.symm v h).trans e2)
    rw [m, m]
    exact add_le_add (mul_le_mul_of_nonneg_left (k _) (by linarith))
      (mul_le_mul_of_nonneg_left (k _) hc)
  · have m : ∀ v : ℤ, turn c x u (update h w v) = (1 + 2 * c) * u (update h w v) := fun v ↦
      turn_stay (Or.inl rfl) (by rw [ev1, ev2]; exact e)
    rw [m, m]
    exact mul_le_mul_of_nonneg_left (hu e1 e2) (by linarith)

/-- **One ring keeps the order.** -/
theorem Rises.after_turn (hL : Long V) (hu : Rises u) (hc : 0 ≤ c) (x : V) :
    Rises (turn c x u) := by
  intro h w b e1 e2
  by_cases h0 : x = w
  · rw [h0]
    exact rises_self hL e1 e2
  by_cases h1 : x = w + 1
  · rw [h1]
    exact hu.next hL hc (Or.inl rfl) e1 e2
  by_cases h2 : x = w - 1
  · rw [h2, sub_eq_add_neg]
    exact hu.next hL hc (Or.inr rfl) (by rw [sub_neg_eq_add]; exact e2)
      (by rw [← sub_eq_add_neg]; exact e1)
  exact hu.far hc h0 h1 h2 e1 e2

variable {J : Type*} [Fintype J] {site : J → V}

theorem Rises.once_pow (hL : Long V) (hu : Rises u) (hc : 0 ≤ c) (n : ℕ) :
    Rises (((exclusionOn site c).once ^ n) u) := by
  induction n with
  | zero => rwa [pow_zero, Module.End.one_apply]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    intro h w b e1 e2
    rw [once_exclusionOn, once_exclusionOn]
    exact sum_le_sum fun i _ ↦ ih.after_turn hL hc (site i) e1 e2

/-- **The exclusion process keeps the order.** -/
theorem rises_semi (hL : Long V) (hu : Rises u) (hc : 0 ≤ c) {t : ℝ} (ht : 0 ≤ t)
    (hT : (exclusionOn site c).Tame u) : Rises ((exclusionOn site c).semi t u) := by
  intro h w b e1 e2
  refine hasSum_le (fun n ↦ ?_) (Rings.hasSum_semi_once hT t _) (Rings.hasSum_semi_once hT t _)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hu.once_pow (site := site) hL hc n e1 e2) (by positivity)) (Real.exp_pos _).le

theorem rises_height (x : V) : Rises fun h : V → ℤ ↦ (h x : ℝ) := by
  intro h w b _ _
  change ((update h w (b - 1) x : ℤ) : ℝ) ≤ ((update h w (b + 1) x : ℤ) : ℝ)
  refine Int.cast_le.2 ?_
  by_cases e : x = w
  · rw [e, update_self, update_self]
    omega
  · rw [update_of_ne e, update_of_ne e]

/-- The mean height at a site grows with the start. -/
theorem meanHeight_rises (hL : Long V) (site : J → V) (hc : 0 ≤ c) {t : ℝ} (ht : 0 ≤ t) (x : V) :
    Rises ((exclusionOn site c).semi t fun h ↦ (h x : ℝ)) :=
  rises_semi hL (rises_height x) hc ht (tame_height site c x)

end FiniteRangeExclusion.Growth.Exact
