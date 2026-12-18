/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Frame.Two
public import HyperbolicLatticeCouplings.Taut.Hyperbolic.Space

/-!
# The statement on hyperbolic groups that is used for lattices with property (T)
-/

set_option autoImplicit false

@[expose] public section

namespace HyperbolicLatticeCouplings.Lib.Taut

/-- A torsion-free cocompact lattice is a hyperbolic group. -/
theorem hyperbolicStatement (K : Type*) [NormedDivisionRing K] [StarRing K]
    [InnerProductSpace ℝ K] [IsHypScalar K] (n : ℕ) : HyperbolicStatement K n := by
  intro hn Γ hΓ
  exact isHyperbolicGroup_of_isUniformLattice hn hΓ

end HyperbolicLatticeCouplings.Lib.Taut
