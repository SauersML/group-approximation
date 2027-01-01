/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Frame.Two
public import QuaternionicCayleyMERigidity.Taut.Hyperbolic.Space

set_option autoImplicit false

/-!
# The statement on hyperbolic groups that is used for lattices with property (T)
-/

@[expose] public section

namespace QuaternionicCayleyMERigidity.Lib.Taut

/-- A torsion-free cocompact lattice is a hyperbolic group. -/
theorem hyperbolicStatement (K : Type*) [NormedDivisionRing K] [StarRing K]
    [InnerProductSpace ℝ K] [IsHypScalar K] (n : ℕ) : HyperbolicStatement K n := by
  intro hn Γ hΓ
  exact isHyperbolicGroup_of_isUniformLattice hn hΓ

end QuaternionicCayleyMERigidity.Lib.Taut
