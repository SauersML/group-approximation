import Mathlib.Analysis.SpecialFunctions.Pow.Real
import GroupApproximation.Growth.Frame.Statement

/-!
# Exponential moments of the height at the origin: the statements

Both bounds for the size of the fluctuations, from above and from below, rest on two facts on the
height at the site `0` when the front starts from a corner.

* `ExactMoment`: one exponential moment is known exactly, for every rule of the family.  The slopes
  of the start determine which one.
* `LowerTail`: if only minima rise, the exponential moments that measure how far the height lies
  below its mean are bounded on the scale `T ^ (1 / 3)`, for all slopes on the scale
  `T ^ (-1 / 3)`.  A corner is the minimum of two other corners whose exact moments are known. -/

set_option autoImplicit false

namespace GroupApproximation.Growth

/-- **The exact exponential moment.**  The start is the corner with the slopes `a`, `b` and height
`0` at the site `0`, and the rates at the two ends of the box belong to these slopes. -/
def ExactMoment : Prop :=
  ∀ (N m : ℕ) (a b c k T : ℝ), 0 < N → 0 ≤ c → 0 ≤ k → 0 ≤ T →
    cornerMean N a b ((grow N m a b c k).semi T fun h : Front ↦
      Real.exp ((a - b) * ((h 0 : ℤ) : ℝ))) =
      Real.exp (cornerRate a b * T)

/-- **The lower tail when only minima rise.**  The start is a corner with small slopes, the rule is
that of equilibrium at slope `0`, also at the two ends of the box.  The size of the box from which
on the bound holds depends on `A` and on the time only. -/
def LowerTail : Prop :=
  ∀ A : ℝ, ∃ C : ℝ, ∀ T : ℝ, 1 ≤ T → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (m : ℕ) (a b β : ℝ),
    |a| ≤ A * T ^ (-(1 / 3) : ℝ) → |b| ≤ A * T ^ (-(1 / 3) : ℝ) → 0 ≤ β →
    β ≤ A * T ^ (-(1 / 3) : ℝ) →
      cornerMean N a b ((grow N m 0 0 0 0).semi T fun h : Front ↦
        Real.exp (-β * (((h 0 : ℤ) : ℝ) - T / 2))) ≤ C

end GroupApproximation.Growth
