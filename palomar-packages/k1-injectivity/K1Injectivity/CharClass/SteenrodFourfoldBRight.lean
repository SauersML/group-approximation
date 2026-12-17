/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.SteenrodFourfoldBLeft

/-! # The right block of `B`'s Leibniz rule, expanded -/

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

/-- **Back index a successor.**  The power of the generator commutes with the
differential, so the boundary identity applies underneath it. -/
theorem padFourR_compBPre_succ (X : TopCat.{0}) (k a M' q' p : ℕ)
    (u : PairIdx X a →₀ ZMod 2) (σ'' : singularSimplices X (M' + 1)) :
    padFourR X k a (M' + 1 + q' + 1) u
        ((groupRingGen ^ p) • phiAtDeg X (M' + 1 + q' + 1) (q' + 1) σ'')
      = padFour X k a (M' + 1 + q') u
          ((groupRingGen ^ p) •
            ((phiAtDeg X (M' + 1 + q') q' σ''
                + swapEnd X (M' + 1 + q') (phiAtDeg X (M' + 1 + q') q' σ''))
              + ∑ jj : Fin (M' + 2),
                  phiAtDeg X (M' + 1 + q') (q' + 1) (faceSimplex X M' jj σ''))) := by
  rw [padFourR_succ_eq', dTgt_smul, dTgt_phiAtDeg_succ X (M' + 1 + q') q' M' σ'']

/-- **Back index `0`.**  No low part, for the same reason as on the left. -/
theorem padFourR_compBPre_zero (X : TopCat.{0}) (k a M' p : ℕ)
    (u : PairIdx X a →₀ ZMod 2) (σ'' : singularSimplices X (M' + 1)) :
    padFourR X k a (M' + 1) u
        ((groupRingGen ^ p) • phiAtDeg X (M' + 1) 0 σ'')
      = padFour X k a M' u
          ((groupRingGen ^ p) •
            ∑ jj : Fin (M' + 2), phiAtDeg X M' 0 (faceSimplex X M' jj σ'')) := by
  rw [padFourR_succ_eq', dTgt_smul, dTgt_phiAtDeg_zero X M' M' σ'']

end

end Steenrod
end CharClass
end K1Injectivity
