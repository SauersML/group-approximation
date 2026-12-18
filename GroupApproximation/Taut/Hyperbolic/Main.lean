import GroupApproximation.Taut.Frame.Two
import GroupApproximation.Taut.Hyperbolic.Space

set_option autoImplicit false

/-!
# The statement on hyperbolic groups that is used for lattices with property (T)
-/

namespace GroupApproximation.Taut

/-- A torsion-free cocompact lattice is a hyperbolic group. -/
theorem hyperbolicStatement (K : Type*) [NormedDivisionRing K] [StarRing K]
    [InnerProductSpace ℝ K] [IsHypScalar K] (n : ℕ) : HyperbolicStatement K n := by
  intro hn Γ hΓ
  exact isHyperbolicGroup_of_isUniformLattice hn hΓ

end GroupApproximation.Taut
