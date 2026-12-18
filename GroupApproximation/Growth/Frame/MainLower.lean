import GroupApproximation.Growth.Frame.Main
import GroupApproximation.Growth.Squeeze.FromBelow
import GroupApproximation.Growth.Variance.Tail

/-!
# The size of the fluctuations from below: the result

`size_from_below`: in equilibrium at slope `0` the mean of `|h_T(0) - T / 2|` is at least a constant
times `T ^ (1 / 3)`, with one constant for all rules of the family.  No hypothesis is left. -/

set_option autoImplicit false

namespace GroupApproximation.Growth

/-- The lower tail of the height at the origin, when only minima rise. -/
theorem lowerTail : LowerTail := by
  intro A
  obtain ⟨K, hK⟩ := Variance.lower_tail A
  refine ⟨K, fun T hT ↦ ?_⟩
  obtain ⟨N₀, _, h⟩ := hK T hT
  exact ⟨N₀, fun N hN m a b β ha hb h0 hβ ↦ h N m hN a b 0 0 β ha hb h0 hβ⟩

/-- **The fluctuations of every rule of the family are at least of the order `T ^ (1 / 3)`.** -/
theorem size_from_below : SizeFromBelow :=
  sizeFromBelow_of least_size (Squeeze.tasepFromBelow_of lowerTail)

end GroupApproximation.Growth
