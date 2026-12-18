import Mathlib.Analysis.SpecialFunctions.Pow.Real
import GroupApproximation.Growth.Frame.Statement

/-!
# The lower tail of the height at the origin: statement

Only minima rise, at rate one.  The start is a corner with slopes `tanh a` on the left of the origin
and `tanh b` on its right, both of the order `T ^ (-1 / 3)`.  Then the height at the origin at time
`T` is below `T / 2` by more than `x * T ^ (1 / 3)` with a probability that falls exponentially in
`x`, uniformly in all large boxes.  `LowerTail` says this for the exponential moment.  The rates at
which the two ends of the box rise are those of arbitrary slopes `tanh a'` and `tanh b'`.

The proof (`Tail.lean`) takes the start as the minimum of two others whose exponential moments are
known exactly.  For last passage percolation the exact exponential moments are due to E. Rains,
arXiv:math/0004082, and the way from them and from the minimum of two starts to the tail is due to
E. Emrah, C. Janjigian and T. Seppäläinen, arXiv:2004.04285, Lemma 4.3.
-/

set_option autoImplicit false

namespace GroupApproximation.Growth.Variance

/-- **The lower tail**, for all slopes and all exponents up to `K₀ * T ^ (-1 / 3)`. -/
def LowerTail : Prop :=
  ∀ K₀ : ℝ, ∃ K : ℝ, ∀ T : ℝ, 1 ≤ T → ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N m : ℕ, N₀ ≤ N →
    ∀ a b a' b' β : ℝ, |a| ≤ K₀ * T ^ (-(1 / 3) : ℝ) → |b| ≤ K₀ * T ^ (-(1 / 3) : ℝ) →
      0 ≤ β → β ≤ K₀ * T ^ (-(1 / 3) : ℝ) →
        cornerMean N a b ((grow N m a' b' 0 0).semi T fun h ↦
          Real.exp (-β * (((h 0 : ℤ) : ℝ) - T / 2))) ≤ K

end GroupApproximation.Growth.Variance
