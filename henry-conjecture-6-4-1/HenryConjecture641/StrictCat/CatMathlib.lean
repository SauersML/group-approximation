/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.Cat
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.MorphismProperty.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
The link between `Cat.lean` (which uses no library) and Mathlib's category theory.
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory

namespace HenryConjecture641.Lib.NUCat

universe u

/-- The category of strict infinity-categories without identities. -/
instance : Category.{u} NUCat.{u} where
  Hom C D := NUCat.Hom C D
  id C := NUCat.Hom.id C
  comp f g := NUCat.Hom.comp f g
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

variable {B C D E : NUCat.{u}}

@[ext] theorem hom_ext {f g : C ⟶ D} (h : ∀ x, NUCat.Hom.toFun f x = NUCat.Hom.toFun g x) : f = g :=
  NUCat.Hom.ext (funext h)

@[simp] theorem id_toFun (x : C.carrier) : NUCat.Hom.toFun (𝟙 C) x = x := rfl

@[simp] theorem comp_toFun (f : C ⟶ D) (g : D ⟶ E) (x : C.carrier) :
    NUCat.Hom.toFun (f ≫ g) x = NUCat.Hom.toFun g (NUCat.Hom.toFun f x) := rfl

/-- Fibrant objects, as a property of objects. -/
def fibrant : ObjectProperty NUCat.{u} := fun C => Fibrant C

/-- Trivial fibrations, as a property of morphisms. -/
def trivFibs : MorphismProperty NUCat.{u} := fun _ _ p => TrivFib p

/-- Trivial fibrations between fibrant objects. -/
def trivFib : MorphismProperty fibrant.{u}.FullSubcategory := fun _ _ p => TrivFib p.hom

/-- `pb` is the pullback in the category. -/
theorem isPullback (f : C ⟶ B) (p : E ⟶ B) :
    IsPullback (P := pb f p) (pbFst f p) (pbSnd f p) f p where
  w := pb_square f p
  isLimit' := ⟨Limits.PullbackCone.IsLimit.mk (pb_square f p)
    (fun s => pbLift s.fst s.snd s.condition) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ h₁ h₂ => pb_hom_ext h₁ h₂)⟩

end HenryConjecture641.Lib.NUCat
