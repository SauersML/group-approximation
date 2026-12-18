import GroupApproximation.Growth.Corner.BoxTail
import GroupApproximation.Growth.Exact.Exclusions
import GroupApproximation.Growth.Frame.Least
import GroupApproximation.Growth.Rings.Main
import GroupApproximation.Growth.Sign.Forms

/-!
# Exclusion processes with different parameters: the result

`exclusions_agree`: from corner starts, and tested with increasing functions at several times,
exclusion processes with two different fixed parameters differ on the large scale by less than any
multiple of the scale.  No hypothesis is left, and no limit law is used.
-/

set_option autoImplicit false

namespace GroupApproximation.Growth

/-- **Exclusion processes with different fixed parameters agree on the large scale.** -/
theorem exclusions_agree : Law.ExclusionsAgree :=
  Exact.exclusionsAgree (falls_of keeps_rising Corner.converges Sign.interpolation_of_rules
    Sign.forms_nonneg) test_rises Corner.converges adjoint_rule

end GroupApproximation.Growth
