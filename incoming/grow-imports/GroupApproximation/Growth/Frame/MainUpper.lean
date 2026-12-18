import GroupApproximation.Growth.Frame.Main
import GroupApproximation.Growth.Frame.Size
import GroupApproximation.Growth.GrowthBound.Main
import GroupApproximation.Growth.Squeeze.Spread

/-!
# The size of the fluctuations from above: the result

`size_of_growth`: in equilibrium at slope `0` the mean of `|h_T(0) - T / 2|` is at most a constant
times `T ^ (1 / 3)`, for every rule of the family.  The constant depends on `m`, `c` and `k`.  No
hypothesis is left. -/

set_option autoImplicit false

namespace GroupApproximation.Growth

/-- **The fluctuations of every rule of the family are at most of the order `T ^ (1 / 3)`.** -/
theorem size_of_growth : SizeOfGrowth :=
  sizeOfGrowth_of equilibrium_squeeze (size_from_j adjoint_rule)
    (Squeeze.sizeBound_of_growthBound Variance.growthBound)

end GroupApproximation.Growth
