import Mathlib
import GroupApproximation.Growth.Frame.Statement

/-!
# The roughness of a front in equilibrium: statement

`StepsSpread`: in equilibrium at slope `0` the mean difference of the heights at `x` and at `0` is at
most `√|x|`.  Together with `CornerMeanOne` this is all that `FlatEndValues` needs of the equilibrium
(`BoxEnd.lean`).
-/

set_option autoImplicit false

namespace GroupApproximation.Growth

/-- The steps of the front are fair and independent, so the height at `x` differs from the height at
`0` by at most `√|x|` in the mean. -/
def StepsSpread : Prop :=
  ∀ (N : ℕ) (x : ℤ), 0 < N → |x| ≤ N →
    cornerMean N 0 0 (fun h ↦ |(h x : ℝ) - h 0|) ≤ √|(x : ℝ)|

end GroupApproximation.Growth
