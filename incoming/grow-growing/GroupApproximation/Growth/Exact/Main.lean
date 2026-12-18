import GroupApproximation.Growth.Corner.BoxTail
import GroupApproximation.Growth.Exact.Weights
import GroupApproximation.Growth.Frame.Least
import GroupApproximation.Growth.Rings.Main
import GroupApproximation.Growth.Sign.Forms

/-!
# Exclusion processes with different parameters: the result

`exclusions_agree`: from corner starts, and tested with increasing functions at several times,
exclusion processes with two different fixed parameters differ on the large scale by less than any
multiple of the scale `ρ`.  The compared quantity `J` is in general itself of the order `ρ`, so
this is a statement to leading order; the size of `J` is not proved here.  A corner has two
different slopes, `a ≠ b`.  No hypothesis is left, and no limit law is used.

`growing_agree`: the comparison of `c` with `0` is uniform in `c`, so `c` may grow more slowly than
`ρ`.  `weights_meet`: the comparison for fixed parameters, with a weight in the start.
-/

set_option autoImplicit false

namespace GroupApproximation.Growth

/-- **Symmetric jumps do not change the large scale**, even if their rate `c` grows with it, as long
as `ρ` is larger than a constant times `1 + c`. -/
theorem growing_agree : Exact.GrowingAgree :=
  Exact.growingAgree (falls_of keeps_rising Corner.converges Sign.interpolation_of_rules
    Sign.forms_nonneg) test_rises Corner.converges adjoint_rule

/-- **Exclusion processes with different fixed parameters agree on the large scale.** -/
theorem exclusions_agree : Law.ExclusionsAgree :=
  Exact.exclusionsAgree growing_agree

/-- **The same with a weight in the start**: a Lipschitz function of compact support of finitely
many heights. -/
theorem weights_meet : Exact.WeightsMeet :=
  Exact.weightsMeet_of test_rises Corner.converges exclusions_agree

end GroupApproximation.Growth
