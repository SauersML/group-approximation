import GroupApproximation.Growth.Frame.TailStatement
import GroupApproximation.Growth.Squeeze.Moment

/-!
# The exact exponential moment, for the rules of the family -/

set_option autoImplicit false

namespace GroupApproximation.Growth

/-- One exponential moment of the height at the origin is known exactly. -/
theorem exactMoment : ExactMoment := by
  intro N m a b c k T hN hc hk hT
  have h1 := Squeeze.exact_moment (m := m) (a := a) (b := b) hN (by linarith : (0 : ℝ) ≤ 1 + c) hc
    hk hT
  have e : (1 + c - c) * cornerRate a b * T = cornerRate a b * T := by ring
  rw [e] at h1
  exact h1

end GroupApproximation.Growth
