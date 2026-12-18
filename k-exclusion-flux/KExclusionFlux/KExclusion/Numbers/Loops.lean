/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Numbers.Squares
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Rings lower the integral along the shift, up to a term at the left end

The *shift* of a profile `h` is a path of profiles: place after place from the left, the height at
the place `r` goes up from `h r` to `h (r + 1) + 1` in unit steps (`shift`, `stage`).  Along this
path the weights of the steps are added.

Compare, for a ring at `k`, two such sums: the ring is applied to every profile on the path of `h`,
or the path is that of the profile after the ring.  The difference at the stage `r` is `gain k r`.
For one `k` it can have either sign.  The sum over all `k` between `m` and `n` is at least a term at
the left end, which tells how a ring at `m` would be felt (`loops`). This term can have either sign,
too; it is zero if a ring at `m` is not felt along the path.

*Proof.*  Most stages cancel, some for one `k`, the others between `k` and `k + 1`.  What is left
over sorts into planes: in the plane `r` only the heights at `r` and `r + 1` move.  There the ring
either raises the place `r + 1`, or it doesn't, and in both cases one path runs around a single row
or column of unit squares; the sign of a unit square decides (`Plane.le`).

*Credit.* To move a profile to its translate one place after the other and to read off a sign in a
plane is the proof of Lemma 3.1 in *Strong KPZ universality for last-passage percolation*, version
of 16 December 2026, repository `nitromannitol/KPZ-universality`: an AI-generated text, unverified
by its own words, produced with agents run by A. Bou-Rabee, Z. Yang and L. Zhang. There a whole row
is updated at once. The form for one particle at a time, for real heights and general rules, is
written out in `research/neighbour-rules-have-diffusive-distances-proof.md` of this repository.
For whole heights and raises by 0 or 1 no area and no smoothing is needed.
-/

@[expose] public section

set_option autoImplicit false

open Finset (Ico)

namespace KExclusionFlux.KExclusion.Numbers

/-! ### Sums over whole numbers in an interval -/

theorem sum_Ico_self (f : ℤ → ℝ) (a : ℤ) : ∑ x ∈ Ico a a, f x = 0 := by
  rw [Finset.Ico_self, Finset.sum_empty]

theorem sum_Ico_succ (f : ℤ → ℝ) {a b : ℤ} (h : a ≤ b) :
    ∑ x ∈ Ico a (b + 1), f x = ∑ x ∈ Ico a b, f x + f b := by
  have h₁ : Ico a (b + 1) = insert b (Ico a b) := by
    ext x
    rw [Finset.mem_insert, Finset.mem_Ico, Finset.mem_Ico]
    omega
  have h₂ : b ∉ Ico a b := fun h₂ ↦ lt_irrefl b (Finset.mem_Ico.1 h₂).2
  rw [h₁, Finset.sum_insert h₂]
  exact add_comm _ _

theorem sum_Ico_bot (f : ℤ → ℝ) {a b : ℤ} (h : a < b) :
    ∑ x ∈ Ico a b, f x = f a + ∑ x ∈ Ico (a + 1) b, f x := by
  have h₁ : Ico a b = insert a (Ico (a + 1) b) := by
    ext x
    rw [Finset.mem_insert, Finset.mem_Ico, Finset.mem_Ico]
    omega
  have h₂ : a ∉ Ico (a + 1) b := fun h₂ ↦ by
    have := (Finset.mem_Ico.1 h₂).1
    omega
  rw [h₁, Finset.sum_insert h₂]

/-! ### One plane -/

/-- Weights `f u v u' v'` of the steps from `(u, v)` to `(u', v')` in a plane, with the sign of the
unit squares and of the steps across. -/
structure Plane (f : ℤ → ℤ → ℤ → ℤ → ℝ) : Prop where
  same : ∀ u v, f u v u v = 0
  curl : ∀ u v, f u v (u + 1) v + f (u + 1) v (u + 1) (v + 1) ≤
    f u v u (v + 1) + f u (v + 1) (u + 1) (v + 1)
  diag : ∀ u v, f u v (u + 1) v + f (u + 1) v (u + 1) (v + 1) ≤ f u v (u + 1) (v + 1)

namespace Plane

variable {f : ℤ → ℤ → ℤ → ℤ → ℝ}

/-- Steps along a vertical line, some of them empty. -/
theorem along (P : Plane f) {φ : ℤ → ℤ} (h₀ : ∀ x, φ x ≤ φ (x + 1))
    (h₁ : ∀ x, φ (x + 1) ≤ φ x + 1) (u : ℤ) {s m : ℤ} (h : s ≤ m) :
    φ s ≤ φ m ∧ ∑ x ∈ Ico s m, f u (φ x) u (φ (x + 1)) =
      ∑ v ∈ Ico (φ s) (φ m), f u v u (v + 1) := by
  induction m, h using Int.leInduction with
  | base => exact ⟨le_rfl, by rw [sum_Ico_self, sum_Ico_self]⟩
  | succ m hm ih =>
    obtain ⟨i₁, i₂⟩ := ih
    have e₀ := h₀ m
    have e₁ := h₁ m
    refine ⟨i₁.trans e₀, ?_⟩
    rw [sum_Ico_succ _ hm, i₂]
    rcases (show φ (m + 1) = φ m ∨ φ (m + 1) = φ m + 1 by omega) with hc | hc
    · rw [hc, P.same, add_zero]
    · rw [hc, sum_Ico_succ _ i₁]

/-- A path to the right that rises from the level `b` to the level `b + 1` at some point has at
least the weight of the path at the level `b`, with the rise at the end. -/
theorem row (P : Plane f) {φ : ℤ → ℤ} {a b : ℤ} (h₀ : ∀ x, b ≤ φ x) (h₁ : ∀ x, φ x ≤ b + 1)
    (h₂ : ∀ x, φ x ≤ φ (x + 1)) (ha : φ a = b) {m : ℤ} (h : a ≤ m) :
    ∑ x ∈ Ico a m, f x b (x + 1) b + (if φ m = b then 0 else f m b m (b + 1)) ≤
      ∑ x ∈ Ico a m, f x (φ x) (x + 1) (φ (x + 1)) := by
  induction m, h using Int.leInduction with
  | base => rw [sum_Ico_self, sum_Ico_self, if_pos ha, add_zero]
  | succ m hm ih =>
    rw [sum_Ico_succ _ hm, sum_Ico_succ _ hm]
    have e₀ := h₀ m
    have e₁ := h₁ m
    have e₂ := h₂ m
    have e₃ := h₁ (m + 1)
    rcases (show φ m = b ∨ φ m = b + 1 by omega) with hb | hb
    · rw [if_pos hb, add_zero] at ih
      rcases (show φ (m + 1) = b ∨ φ (m + 1) = b + 1 by omega) with hc | hc
      · rw [if_pos hc, hb, hc, add_zero]
        linarith
      · have hd := P.diag m b
        rw [if_neg (show φ (m + 1) ≠ b by omega), hb, hc]
        linarith
    · rw [if_neg (show φ m ≠ b by omega)] at ih
      have hc : φ (m + 1) = b + 1 := by omega
      have hd := P.curl m b
      rw [if_neg (show φ (m + 1) ≠ b by omega), hb, hc]
      linarith

/-- A path upwards that moves from the line `b` to the line `b + 1` at some point, or at the end,
has at least the weight of the path that does so at the start. -/
theorem col (P : Plane f) {φ : ℤ → ℤ} {a b : ℤ} (h₀ : ∀ v, b ≤ φ v) (h₁ : ∀ v, φ v ≤ b + 1)
    (h₂ : ∀ v, φ v ≤ φ (v + 1)) (ha : φ a = b) {m : ℤ} (h : a ≤ m) :
    f b a (b + 1) a + ∑ v ∈ Ico a m, f (b + 1) v (b + 1) (v + 1) ≤
      ∑ v ∈ Ico a m, f (φ v) v (φ (v + 1)) (v + 1) +
        (if φ m = b then f b m (b + 1) m else 0) := by
  induction m, h using Int.leInduction with
  | base => rw [sum_Ico_self, sum_Ico_self, if_pos ha, add_zero, zero_add]
  | succ m hm ih =>
    rw [sum_Ico_succ _ hm, sum_Ico_succ _ hm]
    have e₀ := h₀ m
    have e₁ := h₁ m
    have e₂ := h₂ m
    have e₃ := h₁ (m + 1)
    rcases (show φ m = b ∨ φ m = b + 1 by omega) with hb | hb
    · rw [if_pos hb] at ih
      rcases (show φ (m + 1) = b ∨ φ (m + 1) = b + 1 by omega) with hc | hc
      · have hd := P.curl b m
        rw [if_pos hc, hb, hc]
        linarith
      · have hd := P.diag b m
        rw [if_neg (show φ (m + 1) ≠ b by omega), hb, hc]
        linarith
    · rw [if_neg (show φ m ≠ b by omega)] at ih
      have hc : φ (m + 1) = b + 1 := by omega
      rw [if_neg (show φ (m + 1) ≠ b by omega), hb, hc]
      linarith

/-- **What is left over in one plane has a sign.**  The heights at three neighbouring places are
`a`, `b`, `c`.  On the right are the stages of the first and the second place with a ring at the
second applied to every profile, and the stage of the second place with a ring at the first.  On the
left are the same two stages of the profile after a ring at the second place, and the stage of the
second place without a ring. -/
theorem le (P : Plane f) (G : Rule) {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ x ∈ Ico a (G.g a b c + 1), f x (G.g a b c) (x + 1) (G.g a b c) +
        ∑ x ∈ Ico (G.g a b c) (c + 1), f (G.g a b c + 1) x (G.g a b c + 1) (x + 1) +
        ∑ x ∈ Ico b (c + 1), f (b + 1) x (b + 1) (x + 1) ≤
      ∑ x ∈ Ico a (b + 1), f x (G.g x b c) (x + 1) (G.g (x + 1) b c) +
        ∑ x ∈ Ico b (c + 1), f (b + 1) (G.g (b + 1) x c) (b + 1) (G.g (b + 1) (x + 1) c) +
        ∑ x ∈ Ico b (c + 1),
          f (G.g (a + 1) (b + 1) x) x (G.g (a + 1) (b + 1) (x + 1)) (x + 1) := by
  have k₀ : ∀ x, G.g (b + 1) x c ≤ G.g (b + 1) (x + 1) c := fun x ↦
    G.mono le_rfl (by omega) le_rfl
  have k₁ : ∀ x, G.g (b + 1) (x + 1) c ≤ G.g (b + 1) x c + 1 := fun x ↦ by
    rw [← G.add]
    exact G.mono (by omega) le_rfl (by omega)
  have hs : ∑ x ∈ Ico b (c + 1), f (b + 1) (G.g (b + 1) x c) (b + 1) (G.g (b + 1) (x + 1) c) =
      ∑ v ∈ Ico (G.g (b + 1) b c) (G.g (b + 1) (c + 1) c), f (b + 1) v (b + 1) (v + 1) :=
    (P.along (φ := fun x ↦ G.g (b + 1) x c) k₀ k₁ (b + 1) (show b ≤ c + 1 by omega)).2
  rw [G.stop (show c ≤ c + 1 by omega)] at hs
  have y₀ := G.le a b c
  have y₁ := G.le_add a b c
  have s₀ := G.le (b + 1) b c
  have s₁ := G.le_add (b + 1) b c
  have ys : G.g a b c ≤ G.g (b + 1) b c := G.mono (by omega) le_rfl le_rfl
  rw [hs]
  rcases (show G.g a b c = b ∨ G.g a b c = b + 1 by omega) with hy | hy
  · -- the ring at `r + 1` does nothing: a row of unit squares is left
    have key : ∀ x, x ≤ c + 1 → G.g (a + 1) (b + 1) x = b + 1 := fun x hx ↦ by
      have l₁ := G.le (a + 1) (b + 1) x
      have l₂ : G.g (a + 1) (b + 1) x ≤ G.g a b c + 1 := by
        rw [← G.add]
        exact G.mono le_rfl le_rfl hx
      omega
    have ht : ∑ x ∈ Ico b (c + 1),
          f (G.g (a + 1) (b + 1) x) x (G.g (a + 1) (b + 1) (x + 1)) (x + 1) =
        ∑ x ∈ Ico b (c + 1), f (b + 1) x (b + 1) (x + 1) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' := (Finset.mem_Ico.1 hx).2
      rw [key x (by omega), key (x + 1) (by omega)]
    have hr : ∑ x ∈ Ico a (b + 1), f x b (x + 1) b +
          (if G.g (b + 1) b c = b then 0 else f (b + 1) b (b + 1) (b + 1)) ≤
        ∑ x ∈ Ico a (b + 1), f x (G.g x b c) (x + 1) (G.g (x + 1) b c) :=
      P.row (φ := fun x ↦ G.g x b c) (fun x ↦ G.le x b c) (fun x ↦ G.le_add x b c)
        (fun x ↦ G.mono (show x ≤ x + 1 by omega) le_rfl le_rfl) hy (show a ≤ b + 1 by omega)
    rw [ht, hy]
    rcases (show G.g (b + 1) b c = b ∨ G.g (b + 1) b c = b + 1 by omega) with hz | hz
    · rw [if_pos hz, add_zero] at hr
      rw [hz]
      linarith
    · rw [if_neg (show G.g (b + 1) b c ≠ b by omega)] at hr
      rw [hz, sum_Ico_bot _ (show b < c + 1 by omega)]
      linarith
  · -- the ring at `r + 1` raises: a part of a column is left
    have hz : G.g (b + 1) b c = b + 1 := by omega
    have key : ∀ x, a ≤ x → G.g x b c = b + 1 := fun x hx ↦ by
      have l₁ := G.le_add x b c
      have l₂ : G.g a b c ≤ G.g x b c := G.mono hx le_rfl le_rfl
      omega
    have h₁ : ∑ x ∈ Ico a (b + 1), f x (G.g x b c) (x + 1) (G.g (x + 1) b c) =
        ∑ x ∈ Ico a (b + 1), f x (b + 1) (x + 1) (b + 1) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' := (Finset.mem_Ico.1 hx).1
      rw [key x hx', key (x + 1) (by omega)]
    have hc : G.g (a + 1) (b + 1) (c + 1) = b + 1 + 1 := by rw [G.add, hy]
    have h₂ : f (b + 1) (b + 1) (b + 1 + 1) (b + 1) +
          ∑ v ∈ Ico (b + 1) (c + 1), f (b + 1 + 1) v (b + 1 + 1) (v + 1) ≤
        ∑ v ∈ Ico (b + 1) (c + 1),
            f (G.g (a + 1) (b + 1) v) v (G.g (a + 1) (b + 1) (v + 1)) (v + 1) +
          (if G.g (a + 1) (b + 1) (c + 1) = b + 1 then f (b + 1) (c + 1) (b + 1 + 1) (c + 1)
            else 0) :=
      P.col (φ := fun v ↦ G.g (a + 1) (b + 1) v) (fun v ↦ G.le _ _ v) (fun v ↦ G.le_add _ _ v)
        (fun v ↦ G.mono le_rfl le_rfl (show v ≤ v + 1 by omega)) (G.stop le_rfl)
        (show b + 1 ≤ c + 1 by omega)
    rw [if_neg (show G.g (a + 1) (b + 1) (c + 1) ≠ b + 1 by omega), add_zero] at h₂
    have h₃ : ∑ x ∈ Ico b (c + 1),
          f (G.g (a + 1) (b + 1) x) x (G.g (a + 1) (b + 1) (x + 1)) (x + 1) =
        f (b + 1) b (b + 1) (b + 1) + ∑ x ∈ Ico (b + 1) (c + 1),
          f (G.g (a + 1) (b + 1) x) x (G.g (a + 1) (b + 1) (x + 1)) (x + 1) := by
      rw [sum_Ico_bot _ (show b < c + 1 by omega), G.stop (show b ≤ b + 1 by omega),
        G.stop (le_refl (b + 1))]
    have h₄ : ∑ x ∈ Ico b (c + 1), f (b + 1) x (b + 1) (x + 1) =
        f (b + 1) b (b + 1) (b + 1) + ∑ x ∈ Ico (b + 1) (c + 1), f (b + 1) x (b + 1) (x + 1) :=
      sum_Ico_bot _ (show b < c + 1 by omega)
    rw [h₁, h₃, h₄, hy, hz, sum_Ico_succ _ (show a ≤ b + 1 by omega)]
    linarith

end Plane

/-! ### The shift of a profile -/

/-- The profile on the shift of `h` at the moment when the place `r` has the height `x`: the places
before `r` are shifted, those after `r` are not. -/
def shift (h : ℤ → ℤ) (r x : ℤ) : ℤ → ℤ := fun q ↦
  if q < r then h (q + 1) + 1 else if q = r then x else h q

section Shift

variable {h : ℤ → ℤ} {r x q : ℤ}

theorem shift_lt (hq : q < r) : shift h r x q = h (q + 1) + 1 :=
  if_pos hq

theorem shift_self : shift h r x r = x := by
  unfold shift
  rw [if_neg (lt_irrefl r), if_pos rfl]

theorem shift_gt (hq : r < q) : shift h r x q = h q := by
  unfold shift
  rw [if_neg (show ¬ q < r by omega), if_neg (show ¬ q = r by omega)]

/-- Two stages of the shift differ only at their two places. -/
theorem shift_succ (h₁ : q ≠ r) (h₂ : q ≠ r + 1) (y : ℤ) :
    shift h (r + 1) x q = shift h r y q := by
  rcases lt_or_gt_of_ne h₁ with hq | hq
  · rw [shift_lt (show q < r + 1 by omega), shift_lt hq]
  · rw [shift_gt (show r + 1 < q by omega), shift_gt hq]

theorem shift_ne (h₁ : q ≠ r) (y : ℤ) : shift h r x q = shift h r y q := by
  rcases lt_or_gt_of_ne h₁ with hq | hq
  · rw [shift_lt hq, shift_lt hq]
  · rw [shift_gt hq, shift_gt hq]

theorem eq_two {p p' : ℤ → ℤ} {u v : ℤ} (h₀ : ∀ q, q ≠ r → q ≠ r + 1 → p' q = p q)
    (h₁ : p' r = u) (h₂ : p' (r + 1) = v) : p' = two p r u v := by
  funext q
  by_cases hq : q = r
  · rw [hq, h₁, two_left]
  · by_cases hq' : q = r + 1
    · rw [hq', h₂, two_right]
    · rw [h₀ q hq hq', two_ne hq hq']

end Shift

section Rings

variable (G : Rule) (h : ℤ → ℤ) (r x : ℤ)

/-- A ring that comes much later than the moving place: ring and shift commute. -/
theorem ringAt_shift_of_lt {k : ℤ} (hr : r + 1 < k) :
    G.ringAt k (shift h r x) = shift (G.ringAt k h) r x := by
  funext q
  by_cases hq : q = k
  · rw [hq, G.ring_self, shift_gt (show r < k - 1 by omega), shift_gt (show r < k by omega),
      shift_gt (show r < k + 1 by omega), shift_gt (show r < k by omega), G.ring_self]
  · rw [G.ring_ne hq]
    rcases lt_trichotomy q r with h₁ | h₁ | h₁
    · rw [shift_lt h₁, shift_lt h₁, G.ring_ne (show q + 1 ≠ k by omega)]
    · rw [h₁, shift_self, shift_self]
    · rw [shift_gt h₁, shift_gt h₁, G.ring_ne hq]

/-- A ring at `k` on the shifted part is a ring at `k + 1` before the shift. -/
theorem ringAt_shift_of_gt {k : ℤ} (hr : k + 1 < r) :
    G.ringAt k (shift h r x) = shift (G.ringAt (k + 1) h) r x := by
  funext q
  by_cases hq : q = k
  · rw [hq, G.ring_self, shift_lt (show k - 1 < r by omega), shift_lt (show k < r by omega),
      shift_lt (show k + 1 < r by omega), shift_lt (show k < r by omega), G.ring_self, G.add,
      sub_add_cancel, add_sub_cancel_right]
  · rw [G.ring_ne hq]
    rcases lt_trichotomy q r with h₁ | h₁ | h₁
    · rw [shift_lt h₁, shift_lt h₁, G.ring_ne (show q + 1 ≠ k + 1 by omega)]
    · rw [h₁, shift_self, shift_self]
    · rw [shift_gt h₁, shift_gt h₁, G.ring_ne (show q ≠ k + 1 by omega)]

theorem ringAt_succ :
    G.ringAt (r + 1) h (r + 1) = G.g (h r) (h (r + 1)) (h (r + 1 + 1)) := by
  rw [G.ring_self, add_sub_cancel_right]

/-! In the plane `r` all profiles have the form `two (shift h r 0) r u v`. -/

theorem ringAt_shift₁ : G.ringAt (r + 1) (shift h r x) =
    two (shift h r 0) r x (G.g x (h (r + 1)) (h (r + 1 + 1))) := by
  refine eq_two (fun q h₁ h₂ ↦ ?_) ?_ ?_
  · rw [G.ring_ne h₂, shift_ne h₁ 0]
  · rw [G.ring_ne (show r ≠ r + 1 by omega), shift_self]
  · rw [ringAt_succ, shift_self, shift_gt (show r < r + 1 by omega),
      shift_gt (show r < r + 1 + 1 by omega)]

theorem ringAt_shift₂ : G.ringAt (r + 1) (shift h (r + 1) x) =
    two (shift h r 0) r (h (r + 1) + 1) (G.g (h (r + 1) + 1) x (h (r + 1 + 1))) := by
  refine eq_two (fun q h₁ h₂ ↦ ?_) ?_ ?_
  · rw [G.ring_ne h₂, shift_succ h₁ h₂ 0]
  · rw [G.ring_ne (show r ≠ r + 1 by omega), shift_lt (show r < r + 1 by omega)]
  · rw [ringAt_succ, shift_lt (show r < r + 1 by omega), shift_self,
      shift_gt (show r + 1 < r + 1 + 1 by omega)]

theorem ringAt_shift₃ : G.ringAt r (shift h (r + 1) x) =
    two (shift h r 0) r (G.g (h r + 1) (h (r + 1) + 1) x) x := by
  refine eq_two (fun q h₁ h₂ ↦ ?_) ?_ ?_
  · rw [G.ring_ne h₁, shift_succ h₁ h₂ 0]
  · rw [G.ring_self, shift_lt (show r - 1 < r + 1 by omega), shift_lt (show r < r + 1 by omega),
      shift_self, sub_add_cancel]
  · rw [G.ring_ne (show r + 1 ≠ r by omega), shift_self]

theorem shift_eq_two : shift h (r + 1) x = two (shift h r 0) r (h (r + 1) + 1) x :=
  eq_two (fun _ h₁ h₂ ↦ shift_succ h₁ h₂ 0) (shift_lt (by omega)) shift_self

theorem shift_ringAt₁ : shift (G.ringAt (r + 1) h) r x =
    two (shift h r 0) r x (G.g (h r) (h (r + 1)) (h (r + 1 + 1))) := by
  refine eq_two (fun q h₁ h₂ ↦ ?_) shift_self ?_
  · rcases lt_or_gt_of_ne h₁ with hq | hq
    · rw [shift_lt hq, shift_lt hq, G.ring_ne (show q + 1 ≠ r + 1 by omega)]
    · rw [shift_gt hq, shift_gt hq, G.ring_ne h₂]
  · rw [shift_gt (show r < r + 1 by omega), ringAt_succ]

theorem shift_ringAt₂ : shift (G.ringAt (r + 1) h) (r + 1) x =
    two (shift h r 0) r (G.g (h r) (h (r + 1)) (h (r + 1 + 1)) + 1) x := by
  refine eq_two (fun q h₁ h₂ ↦ ?_) ?_ shift_self
  · rcases lt_or_gt_of_ne h₁ with hq | hq
    · rw [shift_lt (show q < r + 1 by omega), shift_lt hq,
        G.ring_ne (show q + 1 ≠ r + 1 by omega)]
    · rw [shift_gt (show r + 1 < q by omega), shift_gt hq, G.ring_ne h₂]
  · rw [shift_lt (show r < r + 1 by omega), ringAt_succ]

end Rings

/-! ### Sums of weights along the shift -/

/-- Weights of steps between profiles for which every plane of two neighbouring places has the right
sign. -/
structure Flow (F : (ℤ → ℤ) → (ℤ → ℤ) → ℝ) : Prop where
  plane : ∀ p r, Plane fun u v u' v' ↦ F (two p r u v) (two p r u' v')

/-- The sum of the weights while the place `r` moves. -/
def stage (F : (ℤ → ℤ) → (ℤ → ℤ) → ℝ) (h : ℤ → ℤ) (r : ℤ) : ℝ :=
  ∑ x ∈ Ico (h r) (h (r + 1) + 1), F (shift h r x) (shift h r (x + 1))

/-- The weights if a ring at `k` is applied to every profile first. -/
def rung (G : Rule) (k : ℤ) (F : (ℤ → ℤ) → (ℤ → ℤ) → ℝ) (p p' : ℤ → ℤ) : ℝ :=
  F (G.ringAt k p) (G.ringAt k p')

/-- The stage `r` with a ring at `k` applied to every profile on the path, minus the stage `r` of
the profile after the ring. -/
def gain (G : Rule) (F : (ℤ → ℤ) → (ℤ → ℤ) → ℝ) (h : ℤ → ℤ) (k r : ℤ) : ℝ :=
  stage (rung G k F) h r - stage F (G.ringAt k h) r

section Stages

variable (G : Rule) (F : (ℤ → ℤ) → (ℤ → ℤ) → ℝ) (h : ℤ → ℤ)

/-- Before the ring nothing is gained. -/
theorem gain_of_lt {k r : ℤ} (hr : r + 1 < k) : gain G F h k r = 0 := by
  have e : stage (rung G k F) h r = stage F (G.ringAt k h) r := by
    rw [stage, stage, G.ring_ne (show r ≠ k by omega), G.ring_ne (show r + 1 ≠ k by omega)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [rung, ringAt_shift_of_lt G h r x hr, ringAt_shift_of_lt G h r (x + 1) hr]
  rw [gain, e, sub_self]

/-- Behind the ring, the ring at `k` on the path does what the ring at `k + 1` does before it. -/
theorem stage_rung_of_gt {k r : ℤ} (hr : k + 1 < r) :
    stage (rung G k F) h r = stage F (G.ringAt (k + 1) h) r := by
  rw [stage, stage, G.ring_ne (show r ≠ k + 1 by omega), G.ring_ne (show r + 1 ≠ k + 1 by omega)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [rung, ringAt_shift_of_gt G h r x hr, ringAt_shift_of_gt G h r (x + 1) hr]

/-- So behind the rings a sum over neighbouring rings has only two terms. -/
theorem sum_gain {m l r : ℤ} (hml : m ≤ l) :
    l < r → ∑ k ∈ Ico (m + 1) (l + 1), gain G F h k r =
      stage (rung G l F) h r - stage (rung G m F) h r := by
  induction l, hml using Int.leInduction with
  | base => exact fun _ ↦ by rw [sum_Ico_self, sub_self]
  | succ l hl ih =>
    intro hr
    rw [sum_Ico_succ _ (show m + 1 ≤ l + 1 by omega), ih (by omega), gain,
      ← stage_rung_of_gt G F h hr]
    ring

variable {F}

/-- **The plane `r`.** -/
theorem stage_le (hF : Flow F) {r : ℤ} (h₁ : h r ≤ h (r + 1)) (h₂ : h (r + 1) ≤ h (r + 1 + 1)) :
    stage F (G.ringAt (r + 1) h) r + stage F (G.ringAt (r + 1) h) (r + 1) + stage F h (r + 1) ≤
      stage (rung G (r + 1) F) h r + stage (rung G (r + 1) F) h (r + 1) +
        stage (rung G r F) h (r + 1) := by
  have key := (hF.plane (shift h r 0) r).le G h₁ h₂
  have e₁ : stage F (G.ringAt (r + 1) h) r =
      ∑ x ∈ Ico (h r) (G.g (h r) (h (r + 1)) (h (r + 1 + 1)) + 1),
        F (two (shift h r 0) r x (G.g (h r) (h (r + 1)) (h (r + 1 + 1))))
          (two (shift h r 0) r (x + 1) (G.g (h r) (h (r + 1)) (h (r + 1 + 1)))) := by
    rw [stage, G.ring_ne (show r ≠ r + 1 by omega), ringAt_succ]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [shift_ringAt₁, shift_ringAt₁]
  have e₂ : stage F (G.ringAt (r + 1) h) (r + 1) =
      ∑ x ∈ Ico (G.g (h r) (h (r + 1)) (h (r + 1 + 1))) (h (r + 1 + 1) + 1),
        F (two (shift h r 0) r (G.g (h r) (h (r + 1)) (h (r + 1 + 1)) + 1) x)
          (two (shift h r 0) r (G.g (h r) (h (r + 1)) (h (r + 1 + 1)) + 1) (x + 1)) := by
    rw [stage, ringAt_succ, G.ring_ne (show r + 1 + 1 ≠ r + 1 by omega)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [shift_ringAt₂, shift_ringAt₂]
  have e₃ : stage F h (r + 1) = ∑ x ∈ Ico (h (r + 1)) (h (r + 1 + 1) + 1),
      F (two (shift h r 0) r (h (r + 1) + 1) x)
        (two (shift h r 0) r (h (r + 1) + 1) (x + 1)) := by
    rw [stage]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [shift_eq_two h r x, shift_eq_two h r (x + 1)]
  have e₄ : stage (rung G (r + 1) F) h r = ∑ x ∈ Ico (h r) (h (r + 1) + 1),
      F (two (shift h r 0) r x (G.g x (h (r + 1)) (h (r + 1 + 1))))
        (two (shift h r 0) r (x + 1) (G.g (x + 1) (h (r + 1)) (h (r + 1 + 1)))) := by
    rw [stage]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [rung, ringAt_shift₁, ringAt_shift₁]
  have e₅ : stage (rung G (r + 1) F) h (r + 1) =
      ∑ x ∈ Ico (h (r + 1)) (h (r + 1 + 1) + 1),
        F (two (shift h r 0) r (h (r + 1) + 1) (G.g (h (r + 1) + 1) x (h (r + 1 + 1))))
          (two (shift h r 0) r (h (r + 1) + 1)
            (G.g (h (r + 1) + 1) (x + 1) (h (r + 1 + 1)))) := by
    rw [stage]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [rung, ringAt_shift₂, ringAt_shift₂]
  have e₆ : stage (rung G r F) h (r + 1) = ∑ x ∈ Ico (h (r + 1)) (h (r + 1 + 1) + 1),
      F (two (shift h r 0) r (G.g (h r + 1) (h (r + 1) + 1) x) x)
        (two (shift h r 0) r (G.g (h r + 1) (h (r + 1) + 1) (x + 1)) (x + 1)) := by
    rw [stage]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [rung, ringAt_shift₃, ringAt_shift₃]
  rw [e₁, e₂, e₃, e₄, e₅, e₆]
  exact key

variable {h}

/-- `loops`, with the right end written as `t + 1`. -/
theorem loops_succ (hF : Flow F) (hh : Monotone h) {m t : ℤ} (hmt : m ≤ t) :
    ∑ r ∈ Ico (m + 1) (t + 1), (stage F h r - stage (rung G m F) h r) ≤
      ∑ k ∈ Ico (m + 1) (t + 1), ∑ r ∈ Ico m (t + 1), gain G F h k r := by
  induction t, hmt using Int.leInduction with
  | base => rw [sum_Ico_self, sum_Ico_self]
  | succ t ht ih =>
    have e₁ : ∑ k ∈ Ico (m + 1) (t + 1), ∑ r ∈ Ico m (t + 1 + 1), gain G F h k r =
        ∑ k ∈ Ico (m + 1) (t + 1), ∑ r ∈ Ico m (t + 1), gain G F h k r +
          (stage (rung G t F) h (t + 1) - stage (rung G m F) h (t + 1)) := by
      rw [← sum_gain G F h ht (show t < t + 1 by omega), ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ sum_Ico_succ _ (by omega)
    have e₂ : ∑ r ∈ Ico m t, gain G F h (t + 1) r = 0 :=
      Finset.sum_eq_zero fun r hr ↦ gain_of_lt G F h (by
        have := (Finset.mem_Ico.1 hr).2
        omega)
    have e₃ : ∑ r ∈ Ico m (t + 1 + 1), gain G F h (t + 1) r =
        gain G F h (t + 1) t + gain G F h (t + 1) (t + 1) := by
      rw [sum_Ico_succ _ (show m ≤ t + 1 by omega), sum_Ico_succ _ ht, e₂, zero_add]
    have e₄ := stage_le G h hF (hh (show t ≤ t + 1 by omega))
      (hh (show t + 1 ≤ t + 1 + 1 by omega))
    have e₅ : gain G F h (t + 1) t =
      stage (rung G (t + 1) F) h t - stage F (G.ringAt (t + 1) h) t := rfl
    have e₆ : gain G F h (t + 1) (t + 1) =
      stage (rung G (t + 1) F) h (t + 1) - stage F (G.ringAt (t + 1) h) (t + 1) := rfl
    rw [sum_Ico_succ _ (show m + 1 ≤ t + 1 by omega), sum_Ico_succ _ (show m + 1 ≤ t + 1 by omega),
      e₁, e₃, e₅, e₆]
    linarith

/-- **Rings lower the integral along the shift, up to a term at the left end.** One ring at each
place `k` with `m < k < n`, the stages `m ≤ r < n`. The sum of all gains is at least the sum over
`m < r < n` of the stage `r` without a ring minus the stage `r` with a ring at `m` applied to every
profile. This sum can have either sign; it is zero if a ring at `m` is not felt along the path. -/
theorem loops (hF : Flow F) (hh : Monotone h) {m n : ℤ} (hmn : m < n) :
    ∑ r ∈ Ico (m + 1) n, (stage F h r - stage (rung G m F) h r) ≤
      ∑ k ∈ Ico (m + 1) n, ∑ r ∈ Ico m n, gain G F h k r := by
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  exact loops_succ G hF hh (by omega)

end Stages

/-! ### The weights that are used -/

/-- The weight of a step after later rings at the places of `L`. -/
def weightAfter (G : Rule) (L : List ℤ) (ψ : ℤ → ℝ) (i j : ℤ) (p p' : ℤ → ℤ) : ℝ :=
  weight ψ i j (G.rings L p) (G.rings L p')

theorem flow_weightAfter (G : Rule) (L : List ℤ) {ψ : ℤ → ℝ} (hψ : Monotone ψ) {i j : ℤ}
    (hij : i < j) :
    Flow (weightAfter G L ψ i j) where
  plane p r :=
    { same := fun _ _ ↦ weight_of_eq rfl
      curl := fun u v ↦ (Square.rings G L (square_two p r u v)).curl hψ hij
      diag := fun u v ↦ (Square.rings G L (square_two p r u v)).diag hψ }

/-- A ring first and then the rings of `L` are the rings of `k :: L`. -/
theorem rung_weightAfter (G : Rule) (k : ℤ) (L : List ℤ) (ψ : ℤ → ℝ) (i j : ℤ) :
    rung G k (weightAfter G L ψ i j) = weightAfter G (k :: L) ψ i j :=
  rfl

end KExclusionFlux.KExclusion.Numbers
