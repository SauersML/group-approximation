/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.SteenrodFourfoldBNat

/-! # The left block of `B`'s Leibniz rule, expanded -/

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

/-- **Front index a successor.**  The boundary of `Φ(e_{p+1} ⊗ σ')` is
`(1 + T) Φ(e_p ⊗ σ')` plus `Φ(e_{p+1} ⊗ ∂σ')`, so the left block splits into the
low part and the face-sum part. -/
theorem padFourL_compBPre_succ (X : TopCat.{0}) (k M p' b : ℕ)
    (σ' : singularSimplices X (M + 1)) (v : PairIdx X b →₀ ZMod 2) :
    padFourL X k (M + 1 + p' + 1) b
        (phiAtDeg X (M + 1 + p' + 1) (p' + 1) σ') v
      = padFour X k (M + 1 + p') b
          ((phiAtDeg X (M + 1 + p') p' σ'
              + swapEnd X (M + 1 + p') (phiAtDeg X (M + 1 + p') p' σ'))
            + ∑ jj : Fin (M + 2),
                phiAtDeg X (M + 1 + p') (p' + 1) (faceSimplex X M jj σ')) v := by
  rw [padFourL_succ_eq', dTgt_phiAtDeg_succ X (M + 1 + p') p' M σ']

/-- **Front index `0`.**  At the Alexander–Whitney end there is no low part. -/
theorem padFourL_compBPre_zero (X : TopCat.{0}) (k M b : ℕ)
    (σ' : singularSimplices X (M + 1)) (v : PairIdx X b →₀ ZMod 2) :
    padFourL X k (M + 1) b (phiAtDeg X (M + 1) 0 σ') v
      = padFour X k M b
          (∑ jj : Fin (M + 2), phiAtDeg X M 0 (faceSimplex X M jj σ')) v := by
  rw [padFourL_succ_eq', dTgt_phiAtDeg_zero X M M σ']

end

end Steenrod
end CharClass
end K1Injectivity
