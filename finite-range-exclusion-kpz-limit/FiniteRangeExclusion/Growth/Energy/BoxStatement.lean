/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import FiniteRangeExclusion.Growth.Frame.Statement

/-!
# The roughness of a front in equilibrium: statement

`StepsSpread`: in equilibrium at slope `0` the mean difference of the heights at `x` and at `0` is at
most `√|x|`.  Together with `CornerMeanOne` this is all that `FlatEndValues` needs of the equilibrium
(`BoxEnd.lean`).
-/

@[expose] public section

set_option autoImplicit false

namespace FiniteRangeExclusion.Growth

/-- The steps of the front are fair and independent, so the height at `x` differs from the height at
`0` by at most `√|x|` in the mean. -/
def StepsSpread : Prop :=
  ∀ (N : ℕ) (x : ℤ), 0 < N → |x| ≤ N →
    cornerMean N 0 0 (fun h ↦ |(h x : ℝ) - h 0|) ≤ √|(x : ℝ)|

end FiniteRangeExclusion.Growth
