/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Exact.RingStatement
public import FiniteRangeExclusion.Growth.Frame.Defs
public import FiniteRangeExclusion.Growth.Variance.Mix

/-!
# From long rings to large boxes and to the line: statements

The exclusion process with parameter `c` (minima rise at rate `1 + c`, maxima fall at rate `c`)
starts in equilibrium at slope `0`, with the height `0` at
the site `0`, and one looks at `h_T(z) - h_0(x)`, the height of the site `z` at the time `T` above
the height of the site `x` at the start.

* `RingBox`: the mean of a function `f` of this number is almost the same on every long ring of even
  length and in every large box.  The function may grow exponentially.
* `LineLimit`: so in large boxes this mean has a limit, `lineMean c T x z f`.  It stands for the
  process on the whole line, which is not constructed here.  It does not depend on the parameter `m`
  of the box, and long rings have the same limit.
* `LinePoint`: what is known on rings about second moments (`RingSpread`, `RingPoint`) holds in the
  limit.  The mean of `h_T(z) - h_0(x)` is the same for all asymmetries.  The mean of
  `(h_T(z) - h_0(x) - k) ^ 2` for the parameter `c` is at least that for the parameter `0`.  Its
  square root is larger by at most `2 * √R + √(4 * c * T / R)`, for every whole number `R > 0`.

With `R` close to `√(c * T)` the last bound is a constant times `(c * T) ^ (1 / 4)`, while the
fluctuations have the order `T ^ (1 / 3)`.
-/

@[expose] public section

set_option autoImplicit false

open Filter Finset Topology

namespace FiniteRangeExclusion.Growth.Exact

/-- The mean of `f (h_T(z) - h_0(x))` on the ring of length `L`. -/
noncomputable def ringGap (L : ℕ) [NeZero L] (c T : ℝ) (x z : ℤ) (f : ℤ → ℝ) : ℝ :=
  (∑ s : Shape L, (ringRule L c).semi T (fun h ↦ f (h (z : ZMod L) - s.1 (x : ZMod L))) s.1) /
    Fintype.card (Shape L)

/-- The mean of `f (h_T(z) - h_0(x))` in the box of size `N`. -/
noncomputable def gapMean (N m : ℕ) (c T : ℝ) (x z : ℤ) (f : ℤ → ℝ) : ℝ :=
  cornerMean N 0 0 fun h ↦ (boxRule N m 0 0 (1 + c) c 0).semi T (fun g ↦ f (g z - h x)) h

/-- **Long rings and large boxes have almost the same means.** -/
def RingBox : Prop :=
  ∀ ⦃f : ℤ → ℝ⦄, Variance.Mild f → ∀ ⦃c T : ℝ⦄, 0 ≤ c → 0 ≤ T → ∀ (x z : ℤ) ⦃ε : ℝ⦄, 0 < ε →
    ∃ N₀ : ℕ, ∀ (L : ℕ) [NeZero L] (N m : ℕ), N₀ ≤ L → 2 ∣ L → N₀ ≤ N →
      |ringGap L c T x z f - gapMean N m c T x z f| ≤ ε

/-- The mean of `f (h_T(z) - h_0(x))` on the line. -/
noncomputable def lineMean (c T : ℝ) (x z : ℤ) (f : ℤ → ℝ) : ℝ :=
  limUnder atTop fun N : ℕ ↦ gapMean N 0 c T x z f

/-- **The means in large boxes converge**, and those on long rings have the same limit. -/
def LineLimit : Prop :=
  ∀ ⦃f : ℤ → ℝ⦄, Variance.Mild f → ∀ ⦃c T : ℝ⦄, 0 ≤ c → 0 ≤ T → ∀ x z : ℤ,
    (∀ m : ℕ, Tendsto (fun N ↦ gapMean N m c T x z f) atTop (𝓝 (lineMean c T x z f))) ∧
      ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → 2 ∣ L →
        |ringGap L c T x z f - lineMean c T x z f| ≤ ε

/-- **On the line the second moment at one site hardly depends on the asymmetry.** -/
def LinePoint : Prop :=
  ∀ ⦃c T : ℝ⦄, 0 ≤ c → 0 ≤ T → ∀ x z : ℤ,
    lineMean c T x z (fun u ↦ (u : ℝ)) = lineMean 0 T x z (fun u ↦ (u : ℝ)) ∧
      ∀ k : ℝ,
        lineMean 0 T x z (fun u ↦ ((u : ℝ) - k) ^ 2) ≤
            lineMean c T x z (fun u ↦ ((u : ℝ) - k) ^ 2) ∧
          ∀ R : ℕ, 0 < R → √(lineMean c T x z fun u ↦ ((u : ℝ) - k) ^ 2) ≤
            √(lineMean 0 T x z fun u ↦ ((u : ℝ) - k) ^ 2) + 2 * √R + √(4 * c * T / R)

end FiniteRangeExclusion.Growth.Exact
