/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.SteenrodFourfoldBEdgeSwap

/-! # The summand with every degree free -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open K1Injectivity.Singular

namespace K1Injectivity
namespace CharClass
namespace Steenrod

noncomputable section

/-- **The summand of `B`, with every degree free.**  `a` and `b` are the two
module degrees, `p` and `q` the two resolution indices, and nothing relates them;
the relations are imposed once, outside, where the sum is formed. -/
noncomputable def bTerm (X : TopCat.{0}) (k a b p q : ℕ) {c d : ℕ}
    (ρ : singularSimplices X c) (τ : singularSimplices X d) :
    TensorIdx (pairFreeCx X) (pairFreeCx X) k →₀ ZMod 2 :=
  padFour X k a b (phiAtDeg X a p ρ) ((groupRingGen ^ p) • phiAtDeg X b q τ)

/-- The differential of the free-degree summand, split into its two blocks. -/
theorem tensorD_bTerm (X : TopCat.{0}) (k a b p q : ℕ) {c d : ℕ}
    (ρ : singularSimplices X c) (τ : singularSimplices X d) :
    tensorD (pairFreeCx X) (pairFreeCx X) k (bTerm X (k + 1) a b p q ρ τ)
      = padFourL X k a b (phiAtDeg X a p ρ)
            ((groupRingGen ^ p) • phiAtDeg X b q τ)
        + padFourR X k a b (phiAtDeg X a p ρ)
            ((groupRingGen ^ p) • phiAtDeg X b q τ) :=
  tensorD_padFour X k a b _ _

end

end Steenrod
end CharClass
end K1Injectivity
