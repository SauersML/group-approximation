/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LerayHirschTransport

/-! # `LerayHirschGraded` transports along an isomorphism of total spaces -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory

namespace K1Injectivity.CharClass

noncomputable section

namespace LH

variable {X P Q : TopCat.{0}}

/-- **`LerayHirschGraded` transports along an isomorphism of total spaces over one
base.**  `e` identifies the total spaces, `hπ` says it lies over the base and `hξ`
that it carries the class to the class.  Both are equations rather than
assumptions about `e`, so the statement holds of whatever supplies them. -/
theorem lerayHirschGraded_of_iso (e : Q ≅ P)
    (π : P ⟶ X) (πQ : Q ⟶ X) (hπ : e.hom ≫ π = πQ)
    (ξ : Hmod2 P 2) (ξQ : Hmod2 Q 2) (hξ : pull e.hom 2 ξ = ξQ)
    {r : ℕ} (L : LerayHirschGraded π ξ r) : LerayHirschGraded πQ ξQ r :=
  lerayHirschGraded_of_bijective πQ ξQ r fun n =>
    bijective_lhSum_of_iso πQ π (Iso.refl X) e
      (by rw [hπ, Iso.refl_hom, Category.comp_id]) ξQ ξ hξ r n
      (bijective_lhSum_of_lhMap π ξ r n (L.bij n))

end LH

end

end K1Injectivity.CharClass
