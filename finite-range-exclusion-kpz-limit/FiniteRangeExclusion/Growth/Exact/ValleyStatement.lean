/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import FiniteRangeExclusion.Growth.Rings.Defs

/-!
# The mean height is supermodular in the heights of the start: statements

Heights are arbitrary functions `h : V → ℤ` on the integers or on the integers modulo `N`.  A site
`x` can move if its two neighbours have the same height; then it is set to this height plus one
(`lift x`) at rate `1 + c`, and to this height minus one (`drop x`) at rate `c`.  For heights with
steps `±1` this is the exclusion process with the rates `1 + c` and `c`: minima rise, maxima
fall.

Let `u` be a function of the heights.  `Valley c u` consists of two families of inequalities.

* `mixed_nonneg`: for two sites that are not neighbours and that can both move, the mixed second
  difference of `u` is nonnegative.  So the influence of a site on `u` grows if other heights grow,
  that is, if the surroundings look more like a valley.
* `skew_nonneg`: let the two sites at distance two from a site have the same height `b`.  The
  influence of the site if both its neighbours have the height `b + 1`, times `1 + c`, is at least
  its influence if both have the height `b - 1`, times `c`.

`StaysValley`: the process in which finitely many sites move keeps both families together, for every
`c ≥ 0` and every function that does not grow too fast (`Tame`).  Neither family would
stay by itself.  `MeanHeightValley`: so the mean height at a fixed site after a fixed time satisfies
both, as a function of the start.

For `c = 0` and steps `±1` the height after some time is a minimum of heights of the start plus
constants, and the first family says that such a minimum is supermodular.
-/

@[expose] public section

set_option autoImplicit false

open Function

namespace FiniteRangeExclusion.Growth.Exact

variable {V : Type*} [CommRing V] [DecidableEq V]

/-- If the neighbours of `x` have the same height, the height at `x` becomes this height plus
one. -/
def lift (x : V) (h : V → ℤ) : V → ℤ :=
  if h (x - 1) = h (x + 1) then update h x (h (x + 1) + 1) else h

/-- If the neighbours of `x` have the same height, the height at `x` becomes this height minus
one. -/
def drop (x : V) (h : V → ℤ) : V → ℤ :=
  if h (x - 1) = h (x + 1) then update h x (h (x + 1) - 1) else h

/-- The exclusion process with the rates `1 + c` and `c`, with moves at the sites `site i`. -/
def exclusionOn {J : Type*} (site : J → V) (c : ℝ) : Rings (V → ℤ) (J ⊕ J) where
  rate := Sum.elim (fun _ ↦ 1 + c) fun _ ↦ c
  move := Sum.elim (fun i ↦ lift (site i)) fun i ↦ drop (site i)

/-- The mixed second difference of `u` at the sites `y` and `z`, whose neighbours have the heights
`a` and `b`. -/
def mixed (h : V → ℤ) (y z : V) (a b : ℤ) (u : (V → ℤ) → ℝ) : ℝ :=
  u (update (update h y (a + 1)) z (b + 1)) + u (update (update h y (a - 1)) z (b - 1)) -
    (u (update (update h y (a + 1)) z (b - 1)) + u (update (update h y (a - 1)) z (b + 1)))

/-- The heights `ζ`, `η`, `ω` at `w - d`, `w + d` and `w`. -/
def three (h : V → ℤ) (w d : V) (ζ η ω : ℤ) : V → ℤ :=
  update (update (update h (w - d) ζ) (w + d) η) w ω

/-- `1 + c` times the influence of `w` between neighbours at the height `b + 1`, minus `c` times its
influence between neighbours at the height `b - 1`. -/
def skew (c : ℝ) (h : V → ℤ) (w d : V) (b : ℤ) (u : (V → ℤ) → ℝ) : ℝ :=
  (1 + c) * (u (three h w d (b + 1) (b + 1) (b + 1 + 1)) -
      u (three h w d (b + 1) (b + 1) (b + 1 - 1))) -
    c * (u (three h w d (b - 1) (b - 1) (b - 1 + 1)) -
      u (three h w d (b - 1) (b - 1) (b - 1 - 1)))

/-- The two families of inequalities. -/
structure Valley (c : ℝ) (u : (V → ℤ) → ℝ) : Prop where
  mixed_nonneg : ∀ ⦃h : V → ℤ⦄ ⦃y z : V⦄ ⦃a b : ℤ⦄, z ≠ y → z ≠ y + 1 → y ≠ z + 1 →
    h (y - 1) = a → h (y + 1) = a → h (z - 1) = b → h (z + 1) = b → 0 ≤ mixed h y z a b u
  skew_nonneg : ∀ ⦃h : V → ℤ⦄ ⦃w : V⦄ ⦃b : ℤ⦄, h (w - 1 - 1) = b → h (w + 1 + 1) = b →
    0 ≤ skew c h w 1 b u

/-- None of the numbers `1, ..., 6` is zero in `V`.  For the integers modulo `N` this says that
there are at least seven sites, and for the integers it is true. -/
def Long (V : Type*) [CommRing V] : Prop :=
  ∀ k : ℕ, 0 < k → k < 7 → (k : V) ≠ 0

/-- **The exclusion process keeps both families.** -/
def StaysValley : Prop :=
  ∀ ⦃V J : Type⦄ [CommRing V] [DecidableEq V] [Fintype J] (site : J → V) ⦃c t : ℝ⦄
    ⦃u : (V → ℤ) → ℝ⦄, Long V → 0 ≤ c → 0 ≤ t → (exclusionOn site c).Tame u → Valley c u →
    Valley c ((exclusionOn site c).semi t u)

/-- **The mean height satisfies both families**, as a function of the start. -/
def MeanHeightValley : Prop :=
  ∀ ⦃V J : Type⦄ [CommRing V] [DecidableEq V] [Fintype J] (site : J → V) ⦃c t : ℝ⦄ (x : V),
    Long V → 0 ≤ c → 0 ≤ t → Valley c ((exclusionOn site c).semi t fun h ↦ (h x : ℝ))

end FiniteRangeExclusion.Growth.Exact
