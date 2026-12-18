import Mathlib.Analysis.SpecialFunctions.Pow.Real
import GroupApproximation.Growth.Frame.Statement

/-!
# The lower tail of the height at the origin: the statement

`LowerTail`: if only minima rise, the exponential moments that measure how far the height at the
site `0` lies below `T / 2` are bounded, for exponents and slopes of the order `T ^ (-1 / 3)`.  For
a start with a corner `T / 2` need not be the mean.  The lower bound for the size of the
fluctuations rests on this. -/

set_option autoImplicit false

namespace GroupApproximation.Growth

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
