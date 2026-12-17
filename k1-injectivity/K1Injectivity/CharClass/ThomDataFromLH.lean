/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.ThomHabs

/-! # The degreewise Thom data, from the two Leray–Hirsch instances alone -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open K1Injectivity.Singular

namespace K1Injectivity.CharClass

noncomputable section

namespace ThomChernDeg

open LH

set_option linter.unusedSectionVars false

variable {X P : TopCat.{0}}

/-- **`relToAbs` is injective at the top degree.** -/
theorem relToAbs_injective_of_graded (Z : Set P)
    (π : P ⟶ X) (π' : TopCat.of Z ⟶ X) (hπ : sInclusion Z ≫ π = π')
    (ξ : Hmod2 P 2) (ξ' : Hmod2 (TopCat.of Z) 2) (hξ : pull (sInclusion Z) 2 ξ = ξ')
    {r : ℕ} (hr : 1 ≤ r)
    (L : LerayHirschGraded π ξ (r + 1)) (L' : LerayHirschGraded π' ξ' r) :
    Function.Injective (relToAbs (ZMod 2) P Z (2 * r)).hom := by
  have hsurj : Function.Surjective (absToSub (ZMod 2) Z (2 * r - 1)).hom :=
    LHCast.absToSub_surjective_of_graded Z π π' hπ ξ ξ' hξ r hr L L'
  have hdeg : 2 * r - 1 + 1 = 2 * r := by omega
  rw [← hdeg]
  exact relToAbs_injective_of_absToSub_surjective (ZMod 2) P Z (2 * r - 1) hsurj

end ThomChernDeg

end

end K1Injectivity.CharClass
