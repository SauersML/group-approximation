/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.MayerVietorisElement
public import K1Injectivity.CharClass.ThomPuncturedRecursion

/-! # Mayer–Vietoris in vanishing form, and the punctured-product recursion's toolkit field -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

namespace K1Injectivity.CharClass

open CategoryTheory Limits TopologicalSpace
open K1Injectivity.Singular

noncomputable section

variable {X : TopCat.{0}}

/-- **Mayer–Vietoris, vanishing form.**  A class of `H^{m+1}(X)` restricting to zero on
both pieces comes from `H^m(U ∩ V)`, which is zero. -/
theorem isZero_cohomology_of_cover (U V : Opens X) (hUV : U ⊔ V = ⊤) (m : ℕ)
    (hI : IsZero (Hmod2 (mvInter U V) m))
    (hU : IsZero (Hmod2 (mvU U) (m + 1)))
    (hV : IsZero (Hmod2 (mvU V) (m + 1))) :
    IsZero (Hmod2 X (m + 1)) := by
  have := ModuleCat.subsingleton_of_isZero hI
  have := ModuleCat.subsingleton_of_isZero hU
  have := ModuleCat.subsingleton_of_isZero hV
  have hsub : ∀ z : Hmod2 X (m + 1), z = 0 := by
    intro z
    obtain ⟨w, hw⟩ := (mvExactX U V hUV m z).1
      ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    rw [← hw, Subsingleton.elim w 0, map_zero]
  have : Subsingleton (Hmod2 X (m + 1)) := ⟨fun a b => by rw [hsub a, hsub b]⟩
  exact ModuleCat.isZero_of_subsingleton _

theorem isZero_cohomology_of_cover' (Z : Type) [TopologicalSpace Z] (U V : Opens Z)
    (hUV : U ⊔ V = ⊤) (m : ℕ)
    (hI : IsZero (cohomologyZMod2 (TopCat.of ↥(U ⊓ V)) m))
    (hU : IsZero (cohomologyZMod2 (TopCat.of ↥U) (m + 1)))
    (hV : IsZero (cohomologyZMod2 (TopCat.of ↥V) (m + 1))) :
    IsZero (cohomologyZMod2 (TopCat.of Z) (m + 1)) :=
  isZero_cohomology_of_cover (X := TopCat.of Z) U V hUV m hI hU hV

end

end K1Injectivity.CharClass
