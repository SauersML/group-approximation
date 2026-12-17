/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.BundleTotalOver
public import K1Injectivity.CharClass.CohomologyBridge
public import K1Injectivity.CharClass.LIXBundlePair
public import K1Injectivity.CharClass.LIXLocalPairClosed
public import K1Injectivity.CharClass.RelativeFunctorial

/-! # The restriction of the bundle pair to the trivialising neighbourhood -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace K1Injectivity.CharClass

open scoped Matrix
open CategoryTheory
open K1Injectivity.STW59

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {dd : Fin ℓ → ℕ} {G : baseM dd → Matrix (VIdx dd) (VIdx dd) ℂ}

/-- The inclusion is a map of pairs, in the form `relPullback` consumes. -/
theorem lixTotalInclOn_mapsTo (hGc : Continuous G)
    (hGu : ∀ m, IsCornerUnitary (Vmat m) (G m)) :
    ∀ w ∈ {w : Bundle.Total
        ((lixBundle G hGc hGu).restrictTo (lixTrivBall hGc hGu)) |
        (w : ↥(lixTrivBall hGc hGu) × (VIdx dd ⊕ VIdx dd → ℂ))
          ∈ Bundle.puncturedSet
            ((lixBundle G hGc hGu).restrictTo (lixTrivBall hGc hGu))},
      (ConcreteCategory.hom
        (cmap (Bundle.totalInclOn (lixBundle G hGc hGu) (lixTrivBall hGc hGu)))) w
        ∈ lixPuncturedInTotal hGc hGu := by
  intro w hw
  exact (Bundle.totalInclOn_mem_puncturedSet_iff (lixBundle G hGc hGu)
    (lixTrivBall hGc hGu) w).mpr hw

/-- **The restriction of the bundle pair to the trivialising neighbourhood.** -/
def lixRes (hGc : Continuous G) (hGu : ∀ m, IsCornerUnitary (Vmat m) (G m)) (n : ℕ) :
    relCohomology (ZMod 2) (lixTotalPair hGc hGu) (lixPuncturedInTotal hGc hGu) n ⟶
      relCohomology (ZMod 2)
        (TopCat.of (Bundle.Total
          ((lixBundle G hGc hGu).restrictTo (lixTrivBall hGc hGu))))
        {w : Bundle.Total ((lixBundle G hGc hGu).restrictTo (lixTrivBall hGc hGu)) |
          (w : ↥(lixTrivBall hGc hGu) × (VIdx dd ⊕ VIdx dd → ℂ))
            ∈ Bundle.puncturedSet
              ((lixBundle G hGc hGu).restrictTo (lixTrivBall hGc hGu))} n :=
  relPullback (ZMod 2)
    (cmap (Bundle.totalInclOn (lixBundle G hGc hGu) (lixTrivBall hGc hGu)))
    (lixTotalInclOn_mapsTo hGc hGu) n

end K1Injectivity.CharClass
