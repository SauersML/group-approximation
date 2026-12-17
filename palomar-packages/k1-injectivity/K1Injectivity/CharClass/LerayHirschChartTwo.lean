/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LerayHirschCover
public import K1Injectivity.CharClass.LerayHirschProduct
public import K1Injectivity.CharClass.LerayHirschTransport

/-! # The chart step, assembled -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass
namespace LH

open CategoryTheory TopologicalSpace

noncomputable section

variable {X P : TopCat.{0}}

/-- **Leray–Hirsch over a trivialising open, at rank two.**  The trivialisation
enters only as an isomorphism of situations carrying one class to the other. -/
theorem LHOver_two_of_prodIso (f : P ⟶ X) (ξ : Hmod2 P 2) (U : Opens X)
    (V : Type) [TopologicalSpace V]
    (eX : opSpace U ≅ TopCat.of V)
    (eP : opSpace (opensComap f U) ≅ KnCP.cpProdTop V 0)
    (hsq : eP.hom ≫ KnCP.cpPrU V 0 = opensRestrict f U ≫ eX.hom)
    (hξ : pull eP.hom 2 (KnCP.cpTaut V) = lhClass f ξ U) :
    LHOver f ξ 2 U :=
  fun n =>
    bijective_lhSum_of_iso (opensRestrict f U) (KnCP.cpPrU V 0) eX eP hsq
      (lhClass f ξ U) (KnCP.cpTaut V) hξ 2 n (bijective_lhSum_cpProd V n)

end

end LH
end CharClass
end K1Injectivity
