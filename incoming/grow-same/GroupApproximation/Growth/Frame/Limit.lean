import GroupApproximation.Growth.Frame.Same
import GroupApproximation.Growth.Line.BoxesFollow
import GroupApproximation.Growth.Line.LineExists
import GroupApproximation.Growth.Rings.Main
import GroupApproximation.Growth.Starts.Every

/-!
# Growth from every start, given the convergence of the exclusion process

**Relative to `ExclusionLimit`**: A. Aggarwal, I. Corwin, M. Hegde, arXiv:2412.18117, Theorem 2.10.
That theorem is a hypothesis here and is not proved.

Window moves of any size, at any rate, do not change the limit law of the exclusion process, from
every start of linear growth, at finitely many places and times jointly (`sameLimit_of`).  The
input is the comparison for corner starts with a weight in the start (`WeightsAgree`). -/

set_option autoImplicit false

namespace GroupApproximation.Growth

/-- **Window moves do not change the limit, relative to `ExclusionLimit`**, if they do not change
the means over corner starts with a weight. -/
theorem sameLimit_of (hW : ExclusionLimit → Law.WeightsAgree) : SameLimit := fun H m ↦
  hasLimit_of H
    (Starts.startsAgree keeps_rising test_rises lineExists boxesFollow (hW H) H) lineExists m

end GroupApproximation.Growth
