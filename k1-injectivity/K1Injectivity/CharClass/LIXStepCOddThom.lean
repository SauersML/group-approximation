/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LIXRestrictionMap
public import K1Injectivity.CharClass.LIXStepCOddLocal
public import K1Injectivity.CharClass.LIXThomClassTerm

/-! # Step C's odd side with the Thom class and the restriction supplied -/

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

/-- **Step C's odd side**, with the Thom class, its nonvanishing and the restriction map
all supplied. -/
theorem lix_topClass_ne_zero_of_thom (hdd : ∀ j, 0 < dd j)
    (hGc : Continuous G) (hGu : ∀ m, IsCornerUnitary (Vmat m) (G m))
    (hGe : ∀ m, G m *ᵥ Sum.elim (aVec m) 0 = Sum.elim (bVec m) 0)
    {HE : ModuleCat.{0} (ZMod 2)}
    (j : relCohomology (ZMod 2) (lixN dd)
          ({lixZero dd}ᶜ : Set (↥sphereOne × baseM dd)) (2 * lixRank dd) ⟶
        cohomologyZMod2 (lixN dd) (2 * lixRank dd))
    (i : cohomologyZMod2 (lixN dd) (2 * lixRank dd) ⟶
        cohomologyZMod2 (TopCat.of ↥({lixZero dd}ᶜ : Set (↥sphereOne × baseM dd)))
          (2 * lixRank dd))
    (hexact : LinearMap.range j.hom = LinearMap.ker i.hom)
    (jE : relCohomology (ZMod 2) (lixTotalPair hGc hGu) (lixPuncturedInTotal hGc hGu)
        (2 * lixRank dd) ⟶ HE)
    (sAbs : HE ⟶ cohomologyZMod2 (lixN dd) (2 * lixRank dd))
    (piStar : cohomologyZMod2 (lixN dd) (2 * lixRank dd) ⟶ HE)
    (hnat : lixSRel hGc hGu hGe (2 * lixRank dd) ≫ j = jE ≫ sAbs)
    (hsection : piStar ≫ sAbs = 𝟙 (cohomologyZMod2 (lixN dd) (2 * lixRank dd)))
    (hsq : lixSRel hGc hGu hGe (2 * lixRank dd)
        ≫ (lixRelModelIso dd (2 * lixRank dd)).hom
      = lixRes hGc hGu (2 * lixRank dd) ≫ (lixLocalPairIsoClosed hGc hGu).hom)
    (hres : Function.Injective (lixRes hGc hGu (2 * lixRank dd)).hom)
    {gamma : cohomologyZMod2 (lixN dd) (2 * lixRank dd)}
    (hclass : jE.hom (lixThomClassTerm hGc hGu) = piStar.hom gamma) :
    gamma ≠ 0 :=
  lix_topClass_ne_zero_of_local hdd hGc hGu hGe j i hexact jE sAbs piStar hnat hsection
    (lixRes hGc hGu (2 * lixRank dd)) hsq hres
    (lixThomClassTerm_ne_zero hGc hGu) hclass

end K1Injectivity.CharClass
