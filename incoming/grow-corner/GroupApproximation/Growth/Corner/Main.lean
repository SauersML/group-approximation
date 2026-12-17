import GroupApproximation.Growth.Corner.BoxMean
import GroupApproximation.Growth.Corner.Ends
import GroupApproximation.Growth.Rings.Main

/-!
# Corners in a box: the values at the ends

The adjoint of the growth rule is `adjoint_rule`; with it `EndValues` holds without a hypothesis.
-/

set_option autoImplicit false

namespace GroupApproximation.Growth

theorem endValues : EndValues :=
  Corner.end_values adjoint_rule

end GroupApproximation.Growth
