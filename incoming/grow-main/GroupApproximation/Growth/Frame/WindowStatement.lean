import GroupApproximation.Growth.Frame.Statement
import GroupApproximation.Growth.GrowthBound.Mean

/-!
# The box and the window: the statement

If only minima rise, the box `{-N, ..., N}` and the window `{0, ..., 2 * N}` with the origin at `N`
are the same model.  The ends of the box rise with the front inside, and what they do to the sites
outside is not seen at the origin.  So everything that is proved for the mean `riseMean` in the
window holds for `cornerMean` in the box, with no error. -/

set_option autoImplicit false

namespace GroupApproximation.Growth

/-- **The box is a window.**  The start has the slopes `a`, `b`, and the rates at the two ends
belong to the slopes `a'`, `b'`. -/
def BoxIsWindow : Prop :=
  ∀ (N m : ℕ) (a b a' b' T : ℝ) (F : ℤ → ℝ), 0 < N → 0 ≤ T → Variance.Mild F →
    cornerMean N a b ((grow N m a' b' 0 0).semi T fun h : Front ↦ F (h 0)) =
      Variance.riseMean N (stepUp a) (stepUp b)
        (Variance.opened (2 * N) (stepUp (-a')) (stepUp b')) T F

end GroupApproximation.Growth
