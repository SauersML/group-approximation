/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import FiniteRangeExclusion.Growth.Frame.Statement

/-!
# Corners in a box: statements

The model is the box of `Frame/Defs.lean`.  Its weights `boxWeight N a b` are multiplied by
`exp (cornerRate a b * t)` under the growth rule.  For `a ≠ b` a function that is `0` far below, or
`1` far above, has a finite mass on one side.  This pays for the energy in the squeeze.

* `CornerMeanOne`: the corner with height `0` at the site `0` is a probability.
* `BoxTail`: the mass of the fronts that are high at a site, for `b < a`, and of those that are low
  there, for `a < b`.
* `TestMass`: on the scale of growth, the mass of a test function centred at half the time, on the
  side where it is finite (`side`), is at most a constant times the unit of height.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

namespace FiniteRangeExclusion.Growth

/-- The corner is a probability. -/
def CornerMeanOne : Prop :=
  ∀ (N : ℕ) (a b : ℝ), 0 < N → HasSum (fun h : Front ↦ if h 0 = 0 then boxWeight N a b h else 0) 1

/-- The integral of a nonnegative function over all fronts of the box. -/
noncomputable def boxMass (N : ℕ) (a b : ℝ) (f : Front → ℝ) : ℝ≥0∞ :=
  ∑' h : Front, ENNReal.ofReal (boxWeight N a b h * f h)

/-- **Tails.**  The mass of the fronts that are high, or low, at the site `y` of the box. -/
def BoxTail : Prop :=
  ∀ (N : ℕ) (a b M : ℝ) (y : ℤ), 0 < N → |y| ≤ N →
    (b < a → boxMass N a b (fun h ↦ if M ≤ h y then 1 else 0) ≤
      ENNReal.ofReal ((1 + 1 / (2 * (a - b))) * Real.exp (-(a - b) * M) *
        Real.exp (|(y : ℝ)| * (a ^ 2 + b ^ 2) / 2))) ∧
    (a < b → boxMass N a b (fun h ↦ if h y ≤ M then 1 else 0) ≤
      ENNReal.ofReal ((1 + 1 / (2 * (b - a))) * Real.exp ((b - a) * M) *
        Real.exp (|(y : ℝ)| * (a ^ 2 + b ^ 2) / 2)))

/-- The side on which a function with values in `[0, 1]` has a finite integral: the function itself
for `b < a`, and its distance from `1` otherwise. -/
noncomputable def side (a b : ℝ) (F : Front → ℝ) (h : Front) : ℝ :=
  if b < a then F h else 1 - F h

/-- **The mass of a test function.**  Heights are measured in units of `ρ`, distances in units of
`ρ ^ 2`, times in units of `ρ ^ 3`.  The function is centred at `s / 2`, and the factor
`exp (cornerRate * s)` is the growth of the weights up to the time `s`. -/
def TestMass : Prop :=
  ∀ (a b Q S : ℝ), a ≠ b → 1 ≤ Q → 0 ≤ S → ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ s : ℝ) (N : ℕ) (A : Finset ℤ)
    (F : Front → ℝ), 1 ≤ ρ → 0 ≤ s → s ≤ S * ρ ^ 3 → Q * ρ ^ 2 ≤ N → (A.card : ℝ) ≤ Q →
    (∀ x ∈ A, |(x : ℝ)| ≤ Q * ρ ^ 2) → IsTest A (s / 2) (Q * ρ) F →
    ENNReal.ofReal (Real.exp (cornerRate (a / ρ) (b / ρ) * s)) *
      boxMass N (a / ρ) (b / ρ) (side (a / ρ) (b / ρ) F) ≤ ENNReal.ofReal (C * ρ)

end FiniteRangeExclusion.Growth
