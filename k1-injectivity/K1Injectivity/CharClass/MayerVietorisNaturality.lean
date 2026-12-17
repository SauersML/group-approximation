/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.MayerVietorisPullAmbient

/-! # Naturality of the Mayer–Vietoris restrictions in a map of covered spaces -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

namespace K1Injectivity.CharClass

open CategoryTheory Limits TopologicalSpace
open K1Injectivity.Singular

noncomputable section

variable {X Y : TopCat.{0}}

/-- The preimage of an open along a map of spaces. -/
abbrev opensComap (f : Y ⟶ X) (U : Opens X) : Opens Y := Opens.comap f.hom U

/-- **The preimage of a cover is a cover.** -/
theorem opensComap_sup_eq_top (f : Y ⟶ X) {U V : Opens X} (hUV : U ⊔ V = ⊤) :
    opensComap f U ⊔ opensComap f V = ⊤ := by
  rw [← map_sup, hUV, map_top]

/-- `f` restricted to the preimage of an open. -/
def opensRestrict (f : Y ⟶ X) (U : Opens X) :
    TopCat.of ((opensComap f U : Opens Y) : Set Y) ⟶ TopCat.of ((U : Opens X) : Set X) :=
  TopCat.ofHom ⟨fun y => ⟨f.hom (y : Y), y.2⟩,
    (f.hom.continuous.comp continuous_subtypeVal).subtype_mk _⟩

/-- `f` restricted to the preimage of the intersection. -/
def interRestrict (f : Y ⟶ X) (U V : Opens X) :
    TopCat.of ((((opensComap f U : Opens Y) : Set Y)
        ∩ ((opensComap f V : Opens Y) : Set Y) : Set Y))
      ⟶ TopCat.of ((((U : Opens X) : Set X) ∩ ((V : Opens X) : Set X) : Set X)) :=
  TopCat.ofHom ⟨fun y => ⟨f.hom (y : Y), y.2.1, y.2.2⟩,
    (f.hom.continuous.comp continuous_subtypeVal).subtype_mk _⟩

theorem opensRestrict_comp_sInclusion (f : Y ⟶ X) (U : Opens X) :
    opensRestrict f U ≫ sInclusion ((U : Opens X) : Set X)
      = sInclusion ((opensComap f U : Opens Y) : Set Y) ≫ f := rfl

theorem interRestrict_comp_subInclusionLeft (f : Y ⟶ X) (U V : Opens X) :
    interRestrict f U V ≫ subInclusion (Set.inter_subset_left
        (s := ((U : Opens X) : Set X)) (t := ((V : Opens X) : Set X)))
      = subInclusion (Set.inter_subset_left
          (s := ((opensComap f U : Opens Y) : Set Y))
          (t := ((opensComap f V : Opens Y) : Set Y))) ≫ opensRestrict f U := rfl

theorem interRestrict_comp_subInclusionRight (f : Y ⟶ X) (U V : Opens X) :
    interRestrict f U V ≫ subInclusion (Set.inter_subset_right
        (s := ((U : Opens X) : Set X)) (t := ((V : Opens X) : Set X)))
      = subInclusion (Set.inter_subset_right
          (s := ((opensComap f U : Opens Y) : Set Y))
          (t := ((opensComap f V : Opens Y) : Set Y))) ≫ opensRestrict f V := rfl

end

end K1Injectivity.CharClass
