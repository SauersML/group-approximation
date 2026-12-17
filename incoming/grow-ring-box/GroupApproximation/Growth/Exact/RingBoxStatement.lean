import GroupApproximation.Growth.Exact.RingStatement
import GroupApproximation.Growth.Frame.Defs
import GroupApproximation.Growth.Variance.Mix

/-!
# From the ring to large boxes: statements

* `RingBox`: the mean of a function `f` of the height at one site after some time is almost the same
  for the exclusion process on a long ring and in a large box.  Both start in equilibrium at slope
  `0`, with the height `0` at the site `0`.  The function may grow exponentially.
* `BoxPoint`: so the bound of `RingPoint` holds in all large boxes.  At one site the standard
  deviation of the height around any number `k` for the asymmetry `c` is at least that for the
  asymmetry `0`, and at most that plus `2 * √R + √(4 * c * T / R)`, for every whole number `R`, up
  to an error `ε` that is as small as one likes if the box is large enough.

With `R` close to `√(c * T)` the difference is a constant times `(c * T) ^ (1 / 4)`, while the
fluctuations have the order `T ^ (1 / 3)`.
-/

set_option autoImplicit false

open Finset

namespace GroupApproximation.Growth.Exact

/-- **A long ring and a large box have almost the same means at one site.** -/
def RingBox : Prop :=
  ∀ ⦃f : ℤ → ℝ⦄, Variance.Mild f → ∀ ⦃c T : ℝ⦄, 0 ≤ c → 0 ≤ T → ∀ (x : ℤ) ⦃ε : ℝ⦄, 0 < ε →
    ∃ N₀ : ℕ, ∀ (L : ℕ) [NeZero L] (N m : ℕ), N₀ ≤ L → 2 ∣ L → N₀ ≤ N →
      |(∑ s : Shape L, (ringRule L c).semi T (fun h ↦ f (h (x : ZMod L))) s.1) /
          Fintype.card (Shape L) -
        cornerMean N 0 0 ((boxRule N m 0 0 (1 + c) c 0).semi T fun h ↦ f (h x))| ≤ ε

/-- The mean of `(h_T(x) - k) ^ 2` in the box of size `N`, for the exclusion process with asymmetry
`c` in equilibrium at slope `0`, with `h_0(0) = 0`. -/
noncomputable def boxSpread (N m : ℕ) (c k T : ℝ) (x : ℤ) : ℝ :=
  cornerMean N 0 0 ((boxRule N m 0 0 (1 + c) c 0).semi T fun h ↦ ((h x : ℝ) - k) ^ 2)

/-- **In large boxes the fluctuations at one site hardly depend on the asymmetry.** -/
def BoxPoint : Prop :=
  ∀ ⦃c T : ℝ⦄, 0 ≤ c → 0 ≤ T → ∀ (k : ℝ) (x : ℤ) (R : ℕ), 0 < R → ∀ ⦃ε : ℝ⦄, 0 < ε →
    ∃ N₀ : ℕ, ∀ N m : ℕ, N₀ ≤ N →
      √(boxSpread N m 0 k T x) ≤ √(boxSpread N m c k T x) + ε ∧
        √(boxSpread N m c k T x) ≤ √(boxSpread N m 0 k T x) + 2 * √R + √(4 * c * T / R) + ε

end GroupApproximation.Growth.Exact
