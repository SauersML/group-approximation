import GroupApproximation.Growth.Frame.Limit
import GroupApproximation.Growth.Frame.Main
import GroupApproximation.Growth.Law.Apart
import GroupApproximation.Growth.Law.Weights

/-!
# Growth from every start, given the convergence of the exclusion process: the result

`sameLimit` is **relative to `ExclusionLimit`**, which is an argument of the statement `SameLimit`:
the convergence of the exclusion process, A. Aggarwal, I. Corwin, M. Hegde, arXiv:2412.18117,
Theorem 2.10.  It is not proved here.  There is no other hypothesis. -/

set_option autoImplicit false

namespace GroupApproximation.Growth

/-- **Window moves do not change the limit of the exclusion process**, from every start of linear
growth, relative to `ExclusionLimit`. -/
theorem sameLimit : SameLimit :=
  sameLimit_of fun H ↦ Law.weightsAgree_of_severalTimes several_times test_rises
    (Law.apartVanishes H boxesFollow lineExists)

end GroupApproximation.Growth
