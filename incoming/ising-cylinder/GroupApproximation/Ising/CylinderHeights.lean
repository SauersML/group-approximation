import Mathlib
import GroupApproximation.Ising.Cylinder
import GroupApproximation.Ising.GroupRemoval
import GroupApproximation.Ising.MassForm

/-!
# The heights of a flat interface in a long cylinder, without hypotheses

At low temperature the flat interface in a long cylinder goes further than `r` from its level with a
probability that is exponentially small in `r`, and it has a group of walls with a large excess with
a probability that is exponentially small in the excess.  The bounds grow with the area of the base,
not with the height of the cylinder.  This is `Heights` of `Ising/Frame/Surface`.

`Ising/Cylinder` proves it from two facts: the law of the interface is nearly given by weights
(`massForm`), and the removal of a group multiplies the weight by a factor that is exponentially
large in its excess (`slabRemoval`).
-/

set_option autoImplicit false

namespace ColdIsing.Frame

variable {k : ℕ}

/-- **In a long cylinder a flat interface seldom goes far from its level**, for every base of
dimension at least two. -/
theorem cylinderHeights (hk : 2 ≤ k) : Heights k :=
  heights hk (massForm (one_le_two.trans hk)) (slabRemoval hk)

end ColdIsing.Frame
