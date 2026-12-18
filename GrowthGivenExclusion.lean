import GrowthGivenExclusion.AnyStart
import GrowthGivenExclusion.AnyStartMain
import GrowthGivenExclusion.AnyStartStatement
import GrowthGivenExclusion.Apart
import GrowthGivenExclusion.Converge
import GrowthGivenExclusion.Every
import GrowthGivenExclusion.EveryStatement
import GrowthGivenExclusion.FixedStart
import GrowthGivenExclusion.Growing
import GrowthGivenExclusion.Limit
import GrowthGivenExclusion.MainLimit
import GrowthGivenExclusion.OneParameter
import GrowthGivenExclusion.Reading
import GrowthGivenExclusion.Relative
import GrowthGivenExclusion.Same

/-!
# Growth from every start, given the convergence of the exclusion process

**This is not a full proof of the limit.**  The theorems here are relative to the convergence of the
exclusion process, which is a hypothesis in them (`ExclusionLimit`): A. Aggarwal, I. Corwin,
M. Hegde, arXiv:2412.18117, Theorem 2.10.  That theorem is not proved here.  For this reason these
files are not part of the library `GroupApproximation`, which they import.

* `Relative.lean`: the hypothesis and the statement of theorem B, `SameLimit`.
* `MainLimit.lean`: `sameLimit`, from every start of linear growth.
* `AnyStartMain.lean`: `Law.same_limit_controlled` and `Law.same_limit_walks`, for many starts at
  once and for random starts.
* `OneParameter.lean`: the hypothesis for one single exclusion process is enough (`hasLimit_all`),
  for instance for the process in which minima rise and nothing falls.
* `Growing.lean`: under the same hypothesis, the rate `c` may grow with the time `T`, more slowly
  than `T ^ (1 / 3)` (`limit_growing`).

What is proved without a hypothesis is in the library: `GroupApproximation.Growth.Frame.Main`,
`MainUpper` and `MainLower`.
-/
