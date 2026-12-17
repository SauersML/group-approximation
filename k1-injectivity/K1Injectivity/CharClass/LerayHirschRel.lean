/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LerayHirschMV
public import K1Injectivity.CharClass.LerayHirschTransport

/-! # Open subspaces, and an open of an open -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass
namespace LH

open CategoryTheory TopologicalSpace
open K1Injectivity.Singular

noncomputable section

variable {X P : TopCat.{0}}

/-! ## 1. The subspace cut out by an open set -/

/-- The subspace of `X` cut out by an open set. -/
abbrev opSpace (A : Opens X) : TopCat.{0} := TopCat.of ((A : Opens X) : Set X)

/-- The inclusion of an open subspace. -/
abbrev opIncl (A : Opens X) : opSpace A ⟶ X := sInclusion ((A : Opens X) : Set X)

/-- An open set of `X`, viewed as an open set of the subspace cut out by `C`. -/
abbrev opRel (A C : Opens X) : Opens (opSpace C) := opensComap (opIncl C) A

@[simp] theorem mem_opRel (A C : Opens X) (x : opSpace C) :
    x ∈ opRel A C ↔ (x : X) ∈ A := Iff.rfl

/-! ## 2. Flattening a nested subtype -/

/-- **An open set inside a larger open set is itself.**  The map is the identity on
points; only the nesting of subtypes changes. -/
def relIso (A C : Opens X) (h : A ≤ C) : opSpace (opRel A C) ≅ opSpace A where
  hom := TopCat.ofHom
    ⟨fun x => ⟨((x : opSpace C) : X), x.2⟩,
      (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _⟩
  inv := TopCat.ofHom
    ⟨fun y => ⟨⟨(y : X), h y.2⟩, y.2⟩,
      (continuous_subtypeVal.subtype_mk _).subtype_mk _⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

@[simp] theorem relIso_hom_apply (A C : Opens X) (h : A ≤ C) (x : opSpace (opRel A C)) :
    (ConcreteCategory.hom (relIso A C h).hom) x = ⟨((x : opSpace C) : X), x.2⟩ := rfl

/-- The inclusion of the relative open into the bigger subspace, followed by that
subspace's inclusion, is the inclusion of the smaller open. -/
theorem relIso_hom_comp_opIncl (A C : Opens X) (h : A ≤ C) :
    (relIso A C h).hom ≫ opIncl A = opIncl (opRel A C) ≫ opIncl C := rfl

/-! ## 3. Preimages -/

/-- The restriction of `f` over a smaller open, read through the two flattenings, is
the restriction of `f` over that open. -/
theorem relIso_square (f : P ⟶ X) (A C : Opens X) (h : A ≤ C)
    (h' : opensComap f A ≤ opensComap f C) :
    (relIso (opensComap f A) (opensComap f C) h').hom ≫ opensRestrict f A
      = opensRestrict (opensRestrict f C) (opRel A C) ≫ (relIso A C h).hom :=
  rfl

/-! ## 4. Two opens cover their union -/

/-- **Inside their union, two opens cover.** -/
theorem opRel_sup_eq_top (A B : Opens X) :
    opRel A (A ⊔ B) ⊔ opRel B (A ⊔ B) = ⊤ := by
  refine Opens.ext (Set.eq_univ_of_forall fun x => ?_)
  have hx : (x : X) ∈ A ⊔ B := x.2
  rw [Opens.coe_sup, Set.mem_union]
  exact hx

end

end LH
end CharClass
end K1Injectivity
