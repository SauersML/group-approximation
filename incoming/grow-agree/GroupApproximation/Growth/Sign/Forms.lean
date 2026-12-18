import GroupApproximation.Growth.Corner.BoxTail
import GroupApproximation.Growth.Sign.Box

/-!
# The two forms and the interpolation, without a hypothesis

`forms_nonneg` and `interpolation_of_rules` are the statements `FormsNonneg` and `Interpolation`.  The
total weight of the fronts with height `0` at the site `0` is one, by `Corner.corner_mean_one`.
-/

set_option autoImplicit false

namespace GroupApproximation.Growth.Sign

theorem corner_finite : CornerFinite := fun N a b hN ↦ (Corner.corner_mean_one N a b hN).summable

theorem forms_nonneg : FormsNonneg := formsNonneg_of_corner corner_finite

theorem interpolation_of_rules : Interpolation := interpolation_of_corner corner_finite

end GroupApproximation.Growth.Sign
