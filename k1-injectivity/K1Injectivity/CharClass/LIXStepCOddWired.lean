/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LIXStepCOddRelative
public import K1Injectivity.CharClass.LIXStepCOddThom

/-! # Step C's odd side, wired to the eight relative terms -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace K1Injectivity.CharClass

open scoped Matrix
open CategoryTheory
open K1Injectivity.STW59
open K1Injectivity.Singular

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {dd : Fin ℓ → ℕ} {G : baseM dd → Matrix (VIdx dd) (VIdx dd) ℂ}

/-- **Step C's odd side, collapsed to the three open hypotheses.**  The eight
relative-cohomology terms of `RelativeSupport` are plugged into
`lix_topClass_ne_zero_of_thom` in place, leaving only `hsq` (the model/restriction
square), `hres` (injectivity of the restriction) and `hclass` (the Thom class pulls
back to `gamma`). -/
theorem lix_topClass_ne_zero_of_three (hdd : ∀ j, 0 < dd j)
    (hGc : Continuous G) (hGu : ∀ m, IsCornerUnitary (Vmat m) (G m))
    (hGe : ∀ m, G m *ᵥ Sum.elim (aVec m) 0 = Sum.elim (bVec m) 0)
    (hsq : lixSRel hGc hGu hGe (2 * lixRank dd)
        ≫ (lixRelModelIso dd (2 * lixRank dd)).hom
      = lixRes hGc hGu (2 * lixRank dd) ≫ (lixLocalPairIsoClosed hGc hGu).hom)
    (hres : Function.Injective (lixRes hGc hGu (2 * lixRank dd)).hom)
    {gamma : cohomologyZMod2 (lixN dd) (2 * lixRank dd)}
    (hclass : (RelativeSupport.lixJE hGc hGu (2 * lixRank dd)).hom
        (lixThomClassTerm hGc hGu)
      = (RelativeSupport.lixPiStar hGc hGu (2 * lixRank dd)).hom gamma) :
    gamma ≠ 0 :=
  lix_topClass_ne_zero_of_thom hdd hGc hGu hGe
    (HE := RelativeSupport.lixHE hGc hGu (2 * lixRank dd))
    (RelativeSupport.lixJ dd (2 * lixRank dd))
    (RelativeSupport.lixI dd (2 * lixRank dd))
    (RelativeSupport.lixHexact dd (2 * lixRank dd))
    (RelativeSupport.lixJE hGc hGu (2 * lixRank dd))
    (RelativeSupport.lixSAbs hGc hGu hGe (2 * lixRank dd))
    (RelativeSupport.lixPiStar hGc hGu (2 * lixRank dd))
    (RelativeSupport.lixHnat hGc hGu hGe (2 * lixRank dd))
    (RelativeSupport.lixHsection hGc hGu hGe (2 * lixRank dd))
    hsq hres hclass

end K1Injectivity.CharClass
