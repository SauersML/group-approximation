import GroupApproximation.Growth.GrowthBound.Main
import GroupApproximation.Growth.Squeeze.Spread

/-!
# The variance of the height of an exclusion process: the result

The statements are in `Statement.lean`.  Here their proofs are put together; no hypothesis is left.

* `variance_bound`: in equilibrium at slope `0` (density `1/2`) the variance of the height at the
  origin at time `T` is at most `(1 + 2 * c) * C * T ^ (2 / 3)`, for the exclusion process with the
  rates `1 + c` and `c`, in all large boxes, with one constant `C` for all `c`.
* `size_bound`: so the mean of `|h_T(0) - T / 2|` is at most `√(1 + 2 * c) * C * T ^ (1 / 3)`.

The bound is due to M. Balázs and T. Seppäläinen, *Order of current variance and diffusivity in the
asymmetric simple exclusion process*, Ann. of Math. 171 (2010), arXiv:math/0608400, Corollary 2.3.
They use couplings and second class particles.  The proof here compares every `c` with `c = 0`
(`Squeeze.comparison_box`) and treats `c = 0` with exact exponential moments (`growthBound`).
-/

set_option autoImplicit false

namespace GroupApproximation.Growth.Variance

/-- **The variance of the height at the origin is at most of the order `T ^ (2 / 3)`.** -/
theorem variance_bound : VarianceBound :=
  varianceBound_of Squeeze.comparison_box growthBound

/-- **The size of the fluctuations is at most of the order `T ^ (1 / 3)`.** -/
theorem size_bound : SizeBound :=
  Squeeze.sizeBound_of_growthBound growthBound

end GroupApproximation.Growth.Variance
