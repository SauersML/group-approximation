/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LerayHirschBridge
public import K1Injectivity.CharClass.LerayHirschColumnPack

/-! # The ladder at general rank -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass
namespace LH

open CategoryTheory
open K1Injectivity.STW59

noncomputable section

variable {X P : TopCat.{0}}

/-- **Leray–Hirsch at general rank**, over the free-module statement. -/
theorem lerayHirschGraded_of_freeTuple (π : P ⟶ X) (ξ : Hmod2 P 2) (r : ℕ)
    (h : HasFreeTuple π ξ r) : LerayHirschGraded π ξ r :=
  lerayHirschGraded_of_bijective π ξ r (fun n => bijective_lhSum_of_freeTuple π ξ r h n)

end

end LH
end CharClass
end K1Injectivity
