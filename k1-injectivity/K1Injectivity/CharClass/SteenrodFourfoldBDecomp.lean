/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.SteenrodFourfoldBSwap

/-! # The diagonal as a sum of decomposables -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open K1Injectivity.Singular
open K1Injectivity.Singular.AlexanderWhitney

namespace K1Injectivity
namespace CharClass
namespace Steenrod

noncomputable section

/-- **The diagonal as a sum over bidegrees**, which with the previous lemma
presents it as a sum of decomposables, one per bidegree and cut. -/
theorem phiAtDeg_eq_sum (X : TopCat.{0}) (m j : ℕ) {N : ℕ}
    (σ : singularSimplices X N) :
    phiAtDeg X m j σ
      = ∑ a ∈ Finset.range (m + 1), cellPair X m a (m - a) (steenrodDiag j a (m - a) σ) :=
  rfl

end

end Steenrod
end CharClass
end K1Injectivity
