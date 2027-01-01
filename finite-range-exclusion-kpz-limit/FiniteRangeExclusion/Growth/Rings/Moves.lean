/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import FiniteRangeExclusion.Growth.Frame.Defs
public import FiniteRangeExclusion.Growth.Rings.Order

/-!
# The moves in a box keep the order and commute with even shifts

* `up_mono`, `down_mono`, `liftLeft_mono`, `liftRight_mono`, `redraw_mono`: every move keeps the
  order of any two fronts.  For a window this uses the same permutation for both fronts: of the two
  fronts one has at least as many steps up in the window as the other, so afterwards all its steps
  are at least those of the other, and one compares the two from the left end or from the right
  end.
* `boxRule_mono`, `boxRule_shift`, `boxRule_nonneg`: the same for all clocks of the box.
* `semi_boxRule_mono`, `semi_boxRule_shift`: the semigroup keeps increasing functions, and it
  commutes with even shifts. -/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped Nat

namespace FiniteRangeExclusion.Growth

namespace Front

theorem le_iff {h g : Front} : h ≤ g ↔ ∀ z, h z ≤ g z :=
  Iff.rfl

theorem ext_iff' {h g : Front} : h = g ↔ ∀ z, h z = g z :=
  ⟨fun e z ↦ by rw [e], fun e ↦ Subtype.ext (funext e)⟩

theorem shift_apply (u : ℤ) (h : Front) (z : ℤ) : h.shift u z = h z + 2 * u :=
  rfl

theorem flip_self (y : ℤ) (h : Front) : h.flip y y = h (y + 1) + h (y - 1) - h y :=
  Function.update_self _ _ _

theorem flip_of_ne {y z : ℤ} (hz : z ≠ y) (h : Front) : h.flip y z = h z :=
  Function.update_of_ne hz _ _

theorem up_apply (y : ℤ) (h : Front) (z : ℤ) :
    h.up y z = if h.Valley y ∧ z = y then h z + 2 else h z := by
  unfold up
  by_cases h1 : h.Valley y
  · rw [if_pos h1]
    by_cases h2 : z = y
    · rw [if_pos ⟨h1, h2⟩, h2, flip_self, h1.1, h1.2]
      ring
    · rw [if_neg fun h3 ↦ h2 h3.2, flip_of_ne h2]
  · rw [if_neg h1, if_neg fun h3 ↦ h1 h3.1]

theorem down_apply (y : ℤ) (h : Front) (z : ℤ) :
    h.down y z = if h.Peak y ∧ z = y then h z - 2 else h z := by
  unfold down
  by_cases h1 : h.Peak y
  · rw [if_pos h1]
    by_cases h2 : z = y
    · rw [if_pos ⟨h1, h2⟩, h2, flip_self, h1.1, h1.2]
      ring
    · rw [if_neg fun h3 ↦ h2 h3.2, flip_of_ne h2]
  · rw [if_neg h1, if_neg fun h3 ↦ h1 h3.1]

/-- A minimum that rises keeps the order. -/
theorem up_mono (y : ℤ) : Monotone (up y) := by
  intro h g hhg
  refine le_iff.2 fun z ↦ ?_
  have hz := le_iff.1 hhg z
  rw [up_apply, up_apply]
  by_cases e : z = y
  · subst e
    have p2 := le_iff.1 hhg (z + 1)
    have p3 := le_iff.1 hhg (z - 1)
    have s1 := g.step z
    have s2 := g.step_left z
    have q1 := h.two_dvd_sub z
    have q2 := g.two_dvd_sub z
    unfold Valley
    split_ifs <;> omega
  · rw [if_neg fun h3 ↦ e h3.2, if_neg fun h3 ↦ e h3.2]
    exact hz

/-- A maximum that falls keeps the order. -/
theorem down_mono (y : ℤ) : Monotone (down y) := by
  intro h g hhg
  refine le_iff.2 fun z ↦ ?_
  have hz := le_iff.1 hhg z
  rw [down_apply, down_apply]
  by_cases e : z = y
  · subst e
    have p2 := le_iff.1 hhg (z + 1)
    have p3 := le_iff.1 hhg (z - 1)
    have s1 := h.step z
    have s2 := h.step_left z
    have q1 := h.two_dvd_sub z
    have q2 := g.two_dvd_sub z
    unfold Peak
    split_ifs <;> omega
  · rw [if_neg fun h3 ↦ e h3.2, if_neg fun h3 ↦ e h3.2]
    exact hz

theorem liftLeft_apply (n s : ℤ) (h : Front) (x : ℤ) : liftLeft n s h x =
    if x ≤ n then h n + (if h (n + 1) = h n + s then 2 * s else 0) + (zigzag x - zigzag n)
      else h x :=
  rfl

theorem liftRight_apply (n s : ℤ) (h : Front) (x : ℤ) : liftRight n s h x =
    if n ≤ x then h n + (if h (n - 1) = h n + s then 2 * s else 0) + (zigzag x - zigzag n)
      else h x :=
  rfl

theorem liftLeft_mono (n : ℤ) {s : ℤ} (hs : s = 1 ∨ s = -1) : Monotone (liftLeft n s) := by
  intro h g hhg
  refine le_iff.2 fun x ↦ ?_
  have hx := le_iff.1 hhg x
  have p1 := le_iff.1 hhg n
  have p2 := le_iff.1 hhg (n + 1)
  have s1 := h.step n
  have s2 := g.step n
  have q1 := h.two_dvd_sub n
  have q2 := g.two_dvd_sub n
  rw [liftLeft_apply, liftLeft_apply]
  rcases hs with rfl | rfl <;> split_ifs <;> omega

theorem liftRight_mono (n : ℤ) {s : ℤ} (hs : s = 1 ∨ s = -1) : Monotone (liftRight n s) := by
  intro h g hhg
  refine le_iff.2 fun x ↦ ?_
  have hx := le_iff.1 hhg x
  have p1 := le_iff.1 hhg n
  have p2 := le_iff.1 hhg (n - 1)
  have s1 := h.step_left n
  have s2 := g.step_left n
  have q1 := h.two_dvd_sub n
  have q2 := g.two_dvd_sub n
  rw [liftRight_apply, liftRight_apply]
  rcases hs with rfl | rfl <;> split_ifs <;> omega

theorem newStep_mono {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) {b b' : ℕ} (hb : b ≤ b') (i : ℕ) :
    newStep σ b i ≤ newStep σ b' i := by
  unfold newStep
  split_ifs <;> omega

theorem redraw_apply {m : ℕ} (x : ℤ) (σ : Equiv.Perm (Fin (m + 1))) (h : Front) (z : ℤ) :
    h.redraw x σ z = redrawn x σ h z :=
  rfl

theorem redraw_outside {m : ℕ} (x : ℤ) (σ : Equiv.Perm (Fin (m + 1))) (h : Front) {z : ℤ}
    (hz : ¬ (x < z ∧ z ≤ x + m)) : h.redraw x σ z = h z := by
  rw [redraw_apply]
  by_cases e : z = x
  · have h1 := redrawn_inside x σ h (Nat.zero_le (m + 1))
    rw [Nat.cast_zero, add_zero, range_zero, sum_empty, add_zero] at h1
    rw [e, h1]
  · exact if_neg (by omega)

/-- Drawing a window anew with the same permutation keeps the order. -/
theorem redraw_mono {m : ℕ} (x : ℤ) (σ : Equiv.Perm (Fin (m + 1))) :
    Monotone (redraw (m := m) x σ) := by
  intro h g hhg
  refine le_iff.2 fun z ↦ ?_
  by_cases hz : x < z ∧ z ≤ x + m
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, z = x + r := ⟨(z - x).toNat, by omega⟩
    have hr : r ≤ m + 1 := by omega
    rw [redraw_apply, redraw_apply, redrawn_inside x σ h hr, redrawn_inside x σ g hr]
    rcases le_total (h.ups m x) (g.ups m x) with hb | hb
    · exact add_le_add (le_iff.1 hhg x) (sum_le_sum fun i _ ↦ newStep_mono σ hb i)
    · have h1 := add_sum_newStep x σ h
      have h2 := add_sum_newStep x σ g
      have h3 := le_iff.1 hhg (x + m + 1)
      have h4 := sum_Ico_eq_sub (newStep σ (h.ups m x)) hr
      have h5 := sum_Ico_eq_sub (newStep σ (g.ups m x)) hr
      have h6 : ∑ i ∈ Ico r (m + 1), newStep σ (g.ups m x) i ≤
          ∑ i ∈ Ico r (m + 1), newStep σ (h.ups m x) i :=
        sum_le_sum fun i _ ↦ newStep_mono σ hb i
      linarith
  · rw [redraw_outside x σ h hz, redraw_outside x σ g hz]
    exact le_iff.1 hhg z

/-! ### Even shifts -/

theorem up_shift (y u : ℤ) (h : Front) : (h.shift u).up y = (h.up y).shift u := by
  refine ext_iff'.2 fun z ↦ ?_
  rw [shift_apply, up_apply, up_apply]
  unfold Valley
  simp only [shift_apply]
  split_ifs <;> omega

theorem down_shift (y u : ℤ) (h : Front) : (h.shift u).down y = (h.down y).shift u := by
  refine ext_iff'.2 fun z ↦ ?_
  rw [shift_apply, down_apply, down_apply]
  unfold Peak
  simp only [shift_apply]
  split_ifs <;> omega

theorem liftLeft_shift (n s u : ℤ) (h : Front) :
    liftLeft n s (h.shift u) = (liftLeft n s h).shift u := by
  refine ext_iff'.2 fun z ↦ ?_
  rw [shift_apply, liftLeft_apply, liftLeft_apply]
  simp only [shift_apply]
  split_ifs <;> omega

theorem liftRight_shift (n s u : ℤ) (h : Front) :
    liftRight n s (h.shift u) = (liftRight n s h).shift u := by
  refine ext_iff'.2 fun z ↦ ?_
  rw [shift_apply, liftRight_apply, liftRight_apply]
  simp only [shift_apply]
  split_ifs <;> omega

theorem ups_shift (m : ℕ) (x u : ℤ) (h : Front) : (h.shift u).ups m x = h.ups m x := by
  unfold ups
  refine congrArg Finset.card (filter_congr fun i _ ↦ ?_)
  rw [shift_apply, shift_apply]
  constructor <;> intro e <;> omega

theorem redraw_shift {m : ℕ} (x : ℤ) (σ : Equiv.Perm (Fin (m + 1))) (u : ℤ) (h : Front) :
    (h.shift u).redraw x σ = (h.redraw x σ).shift u := by
  refine ext_iff'.2 fun z ↦ ?_
  rw [shift_apply, redraw_apply, redraw_apply, redrawn, redrawn, ups_shift, shift_apply,
    shift_apply]
  split_ifs <;> ring

end Front

/-! ### All clocks of the box -/

theorem stepUp_nonneg (a : ℝ) : 0 ≤ stepUp a := by
  have h := Real.cosh_pos a
  unfold stepUp
  positivity

variable {N m : ℕ} {a b p q k : ℝ}

theorem boxRule_nonneg (hp : 0 ≤ p) (hq : 0 ≤ q) (hk : 0 ≤ k) : (boxRule N m a b p q k).Nonneg := by
  rintro ((y | y) | (s | s) | w)
  · exact hp
  · exact hq
  · change 0 ≤ if s then p * stepUp (-a) else q * stepUp a
    split_ifs
    · exact mul_nonneg hp (stepUp_nonneg _)
    · exact mul_nonneg hq (stepUp_nonneg _)
  · change 0 ≤ if s then p * stepUp b else q * stepUp (-b)
    split_ifs
    · exact mul_nonneg hp (stepUp_nonneg _)
    · exact mul_nonneg hq (stepUp_nonneg _)
  · change 0 ≤ k / ((m + 1)! : ℝ)
    positivity

theorem sign_eq (s : Bool) :
    (if s then (1 : ℤ) else -1) = 1 ∨ (if s then (1 : ℤ) else -1) = -1 := by
  cases s
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- **Every move keeps the order.** -/
theorem boxRule_mono (i : BoxClock N m) : Monotone ((boxRule N m a b p q k).move i) := by
  rcases i with ((y | y) | (s | s) | w)
  · exact Front.up_mono y
  · exact Front.down_mono y
  · exact Front.liftLeft_mono _ (sign_eq s)
  · exact Front.liftRight_mono _ (sign_eq s)
  · exact Front.redraw_mono w.1 w.2

/-- **Every move commutes with even shifts.** -/
theorem boxRule_shift (i : BoxClock N m) (u : ℤ) (h : Front) :
    (boxRule N m a b p q k).move i (h.shift u) = ((boxRule N m a b p q k).move i h).shift u := by
  rcases i with ((y | y) | (s | s) | w)
  · exact Front.up_shift y u h
  · exact Front.down_shift y u h
  · exact Front.liftLeft_shift _ _ u h
  · exact Front.liftRight_shift _ _ u h
  · exact Front.redraw_shift w.1 w.2 u h

/-- The semigroup of the box keeps increasing functions. -/
theorem semi_boxRule_mono (hp : 0 ≤ p) (hq : 0 ≤ q) (hk : 0 ≤ k) {t : ℝ} (ht : 0 ≤ t)
    {G : Front → ℝ} (hG : (boxRule N m a b p q k).Tame G) (hm : Monotone G) :
    Monotone ((boxRule N m a b p q k).semi t G) :=
  Rings.semi_mono (boxRule_nonneg hp hq hk) boxRule_mono ht hG hm

/-- The semigroup of the box commutes with even shifts. -/
theorem semi_boxRule_shift (t : ℝ) (G : Front → ℝ) (u : ℤ) (h : Front) :
    (boxRule N m a b p q k).semi t G (h.shift u) =
      (boxRule N m a b p q k).semi t (fun g ↦ G (g.shift u)) h :=
  Rings.semi_comm (σ := Front.shift u) (fun i h ↦ boxRule_shift i u h) t G h

end FiniteRangeExclusion.Growth
