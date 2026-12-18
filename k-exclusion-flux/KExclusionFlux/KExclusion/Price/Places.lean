/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Apart.Meeting

/-!
# Places where two families of ways meet: definitions

This file contains definitions only.  Nothing is proved here.  `flat` is defined in
`KExclusion/Price/Contact`, and `FirstMeetsAt` and `PassesBy` in `KExclusion/Apart/Meeting`.

Two families of ways start at the time `0`, at the places `0` and `l`, and go to a flat end at the
time `N`.  A step to the right costs `K - p`, a step to the left costs `p`.

* `usual K p n y`: the usual price of a way through `n` units of time that ends `y` places to the
  right of its start.
* `GoodPlace K p δ ω Q k z`: ways between places near `z` have nearly the usual price, up to
  `δ * Q`, in the `Q` units of time before the time `k`, in the `Q` units after the time `k + 1`,
  and in all these `2 * Q + 1` units together.
* `Passes K p ω l N k z`: both families have a best way that is at `z` at some moment of the unit of
  time number `k`.  The definition compares prices at whole times only, and leaves out what is paid
  in this unit.  So it is a little weaker.
* `MeetsWellIn K p δ ω l N Q k`: the first whole time at which the two families meet is `k + 1`, the
  unit number `k` is not among the first `Q` units, and every place where best ways of both families
  pass at this time is good.
* `MeetsWell K p δ ω l N t Q`: this is so for some `k < t`.
-/

@[expose] public section

set_option autoImplicit false

namespace KExclusionFlux.KExclusion.Price

/-- The usual price of a way through `n` units of time that ends `y` places to the right. -/
noncomputable def usual (K p : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  n * (speed K p + gap (speed K) K p (y / n))

/-- Around the place `z` and the unit of time number `k`, prices are nearly the usual ones. -/
def GoodPlace (K p δ : ℝ) (ω : Blocks) (Q k : ℕ) (z : ℤ) : Prop :=
  ∀ x y : ℤ, |x - z| ≤ Q → |y - z| ≤ Q →
    |price (K - p) p Set.univ ω (k - Q) Q x y - usual K p Q (y - x)| ≤ δ * Q ∧
    |price (K - p) p Set.univ ω (k - Q) (2 * Q + 1) x y - usual K p (2 * Q + 1) (y - x)| ≤ δ * Q ∧
    |price (K - p) p Set.univ ω (k + 1) Q x y - usual K p Q (y - x)| ≤ δ * Q

/-- Best ways from `0` and from `l` pass the place `z` in the unit of time number `k`. -/
def Passes (K p : ℝ) (ω : Blocks) (l : ℤ) (N k : ℕ) (z : ℤ) : Prop :=
  price (K - p) p Set.univ ω 0 k 0 z + flat K p ω (k + 1) (N - (k + 1)) z ≤ flat K p ω 0 N 0 ∧
    price (K - p) p Set.univ ω 0 k l z + flat K p ω (k + 1) (N - (k + 1)) z ≤ flat K p ω 0 N l

/-- The two families meet first in the unit of time number `k`, and only at good places. If the
families meet, there is at least one such place, so the condition is never empty. -/
def MeetsWellIn (K p δ : ℝ) (ω : Blocks) (l : ℤ) (N Q k : ℕ) : Prop :=
  FirstMeetsAt K p ω l N (k + 1) ∧ Q ≤ k ∧
    ∀ z : ℤ, Passes K p ω l N k z → PassesBy K p ω 0 N (k + 1) z → PassesBy K p ω l N (k + 1) z →
      GoodPlace K p δ ω Q k z

/-- The two families meet until the time `t`, and where they meet first, the place is good. -/
def MeetsWell (K p δ : ℝ) (ω : Blocks) (l : ℤ) (N t Q : ℕ) : Prop :=
  ∃ k < t, MeetsWellIn K p δ ω l N Q k

end KExclusionFlux.KExclusion.Price
