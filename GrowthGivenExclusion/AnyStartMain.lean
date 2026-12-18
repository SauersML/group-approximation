import GroupApproximation.Growth.Corner.BoxTail
import GrowthGivenExclusion.MainLimit
import GrowthGivenExclusion.AnyStart

/-!
# Many starts at once, and random starts: the results

Both theorems are **relative to `ExclusionLimit`**, which is an argument of their statements: the
convergence of the exclusion process, A. Aggarwal, I. Corwin, M. Hegde, arXiv:2412.18117,
Theorem 2.10.  It is not proved here.  There is no other hypothesis.
-/

set_option autoImplicit false

namespace GroupApproximation.Growth.Law

/-- **Window moves do not change the limit of the exclusion process**, uniformly for all starts in a
compact set, relative to `ExclusionLimit`. -/
theorem same_limit_controlled : SameLimitControlled :=
  sameLimitControlled sameLimit

/-- **Window moves do not change the limit of the exclusion process**, from two random walks, so
also from equilibrium between the sites `-N` and `N`, for every `N`; relative to
`ExclusionLimit`. -/
theorem same_limit_walks : SameLimitWalks :=
  sameLimitWalks sameLimit Corner.corner_mean_one

end GroupApproximation.Growth.Law
