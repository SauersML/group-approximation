/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LerayHirschChartTwo
public import K1Injectivity.CharClass.LerayHirschColumnPack

/-! # The chart step at general rank -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass
namespace LH

open CategoryTheory TopologicalSpace
open K1Injectivity.STW59

noncomputable section

variable {X P : TopCat.{0}}

/-- **The chart step at general rank.**  Over an open set of the base whose part of
the total space is a product with `ℂP^d`, compatibly with the projections and with
the class, Leray–Hirsch holds at rank `d + 1`.

The rank-two case is `LHOver_two_of_prodIso`; the only difference is which product
instance is fed in, and at general rank that is the ladder. -/
theorem LHOver_of_prodIso (f : P ⟶ X) (ξ : Hmod2 P 2) (U : Opens X) (d : ℕ) (hd : 1 ≤ d)
    (V : Type) [TopologicalSpace V]
    (hfree : HasFreeTuple (KnCP.cpFst V d) (pull (KnCP.cpSnd V d) 2 (cpGen d hd)) (d + 1))
    (eX : opSpace U ≅ TopCat.of V)
    (eP : opSpace (opensComap f U) ≅ TopCat.of (V × CP d))
    (hsq : eP.hom ≫ KnCP.cpFst V d = opensRestrict f U ≫ eX.hom)
    (hξ : pull eP.hom 2 (pull (KnCP.cpSnd V d) 2 (cpGen d hd)) = lhClass f ξ U) :
    LHOver f ξ (d + 1) U :=
  fun n =>
    bijective_lhSum_of_iso (opensRestrict f U) (KnCP.cpFst V d) eX eP hsq
      (lhClass f ξ U) (pull (KnCP.cpSnd V d) 2 (cpGen d hd)) hξ (d + 1) n
      (bijective_lhSum_of_freeTuple _ _ _ hfree n)

end

end LH
end CharClass
end K1Injectivity
