import GroupApproximation.Taut.Frame.Interface
import GroupApproximation.Taut.Model.DeformSpace

/-!
# Hyperbolic space has the properties listed in `Deform.Space`

This is the statement `HypSpaceExists`, for the ball model over the real numbers, the complex numbers
and the quaternions at once. The space itself is `hypSpace`.
-/

set_option autoImplicit false

open MeasureTheory

namespace GroupApproximation.Taut

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  [MeasurableSpace K] [BorelSpace K] {n : ℕ}

theorem isHypSpace_hypSpace (hn : 2 ≤ n) : IsHypSpace (hypSpace (K := K) hn) where
  dist_eq _ _ := rfl
  frame_eq := coe_frameEquiv
  β_eq _ _ := rfl
  ν_eq _ := rfl
  h_eq := rfl

variable (K n) in
theorem hypSpaceExists : HypSpaceExists K n := fun hn => ⟨hypSpace hn, isHypSpace_hypSpace hn⟩

end GroupApproximation.Taut
