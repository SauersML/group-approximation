/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Contact

/-!
# The place where two families meet is typical: statement

This file contains definitions only.  Nothing is proved here.

Two families of ways start at the time `0`, one at the place `0` and one at the place `l`.  At the
end, after `N` units of time, every place costs nothing.

* `FirstMeetsAt K p ω l N s`: the two families meet at the time `s`, and at no earlier whole time.
* `PassesBy K p ω x N s z`: seen from every whole time before `s`, a best way from `x` can go over
  the place `z` at the time `s`, and this costs at most the rings of `z` in the last unit of time
  before `s` more.
* `TypicalNear K p ω Q δ C₀ z s`: look at the box of all places at a distance of at most `C₀ * Q`
  from `z` and all times at a distance of at most `C₀ * Q` from `s`.  All prices between places and
  times of the box are typical up to `δ * Q`, and no clock of the box rings more than `δ * Q` times
  in one unit of time.
* `TypicalMeeting K p`: with probability close to one the two families meet before the time `L ^ A`.
  Let `s` be the first such time.  Then the box around every place `z` that best ways of both
  families pass by at the time `s` is typical, and it lies after the beginning.  Here `Q` is
  `κ * log L`, for any `κ > 0`, and `l` is between `L ^ ε` and `L`.

*Whole times.*  The first moment `s'` at which best ways of the two families meet need not be a
whole time.  Let it be in the unit of time that ends at `s`, and let them meet at the place `z`.
Then they pass by `z` at the time `s`, as in `PassesBy`.  For, let a best way be at `q` at the whole
time `t < s`.  It may wait at `z` from `s'` to `s`, which costs at most the rings of `z` in this
unit.  And the rest of the way costs at `(z, s)` at most what it costs at `(z, s')`: go at once to
the place where the best way from `(z, s')` is at the time `s`.

*Order of the constants.*  `A` comes first and depends on `K` and `p` only.  Then `ε`, `κ`, `δ`,
`C₀` and `η` are arbitrary, and then `L` is large.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory

namespace KExclusionFlux.KExclusion.Price

/-- The time `s` is the first whole time at which the two families meet. -/
def FirstMeetsAt (K p : ℝ) (ω : Blocks) (l : ℤ) (N s : ℕ) : Prop :=
  MeetsAt K p ω l N s ∧ ∀ t < s, ¬ MeetsAt K p ω l N t

/-- For every whole time `t < s` there is a place `q` on a best way from `x` such that the way on
from `q` over the place `z` at the time `s` costs at most the rings of `z` in the last unit of time
before `s` more than the best one. -/
def PassesBy (K p : ℝ) (ω : Blocks) (x : ℤ) (N s : ℕ) (z : ℤ) : Prop :=
  ∀ t < s, ∃ q : ℤ,
    price (K - p) p Set.univ ω 0 t x q + flat K p ω t (N - t) q = flat K p ω 0 N x ∧
      price (K - p) p Set.univ ω t (s - t) q z + flat K p ω s (N - s) z ≤
        flat K p ω t (N - t) q + ((ω (z, s - 1)).1 : ℝ)

/-- In the box of the radius `C₀ * Q` around the place `z` and the time `s` all prices are typical
up to `δ * Q`, and no clock rings more than `δ * Q` times in a unit of time. -/
def TypicalNear (K p : ℝ) (ω : Blocks) (Q δ C₀ : ℝ) (z : ℤ) (s : ℕ) : Prop :=
  (∀ (m n : ℕ) (u v : ℤ), 1 ≤ n → (s : ℝ) - C₀ * Q ≤ m → (m : ℝ) + n ≤ s + C₀ * Q →
    |(u : ℝ) - z| ≤ C₀ * Q → |(v : ℝ) - z| ≤ C₀ * Q →
      |price (K - p) p Set.univ ω m n u v -
        n * (speed K p + gap (speed K) K p (((v : ℝ) - u) / n))| ≤ δ * Q) ∧
    ∀ (k : ℕ) (u : ℤ), (s : ℝ) - C₀ * Q ≤ k → (k : ℝ) ≤ s + C₀ * Q → |(u : ℝ) - z| ≤ C₀ * Q →
      ((ω (u, k)).1 : ℝ) ≤ δ * Q

/-- **The place where the two families meet is typical.** -/
def TypicalMeeting (K p : ℝ) : Prop :=
  ∃ A : ℕ, 1 ≤ A ∧ ∀ ε κ δ C₀ η : ℝ, 0 < ε → 0 < κ → 0 < δ → 0 < C₀ → 0 < η →
    ∀ᶠ L : ℕ in atTop, ∀ l : ℕ, (L : ℝ) ^ ε ≤ l → l ≤ L → ∀ N : ℕ, 2 * L ^ A ≤ N →
      blockLaw.real {ω | ¬ ∃ s ≤ L ^ A, FirstMeetsAt K p ω l N s ∧
        C₀ * (κ * Real.log L) ≤ s ∧ ∀ z, PassesBy K p ω 0 N s z → PassesBy K p ω l N s z →
          TypicalNear K p ω (κ * Real.log L) δ C₀ z s} ≤ η

end KExclusionFlux.KExclusion.Price
