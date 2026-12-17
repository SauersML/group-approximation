/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.SteenrodFourfoldBConnect

/-! # The edge bidegree cancels for a different reason -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open K1Injectivity.Singular

namespace K1Injectivity
namespace CharClass
namespace Steenrod

noncomputable section

/-- **The diagonal of a `0`-simplex is symmetric.**  `Φ₀(x)` is `x ⊗ x`, and the
factor swap fixes it.  This is why, at the bidegree with nothing in the front
face, the surviving swap family comes from the right block rather than from the
left, which vanishes there. -/
theorem swapEnd_phiAtDeg_degree_zero (X : TopCat.{0}) (ρ : singularSimplices X 0) :
    swapEnd X 0 (phiAtDeg X 0 0 ρ) = phiAtDeg X 0 0 ρ := by
  rw [phiAtDeg_eq_sum, Finset.sum_range_one, swapEnd_cellPair,
    tensorSwap_steenrodDiag_degree_zero]

end

end Steenrod
end CharClass
end K1Injectivity
