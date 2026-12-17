/-
The link between `Cat.lean` (which uses no library) and Mathlib's category theory.
Written against the sources of Mathlib v4.32.0. NOT COMPILED YET: no Mathlib build on this machine.
Adjust the first import to the place where `Cat.lean` lands.
-/
import GroupApproximation.StrictCat.Cat
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.MorphismProperty.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

set_option autoImplicit false

open CategoryTheory

namespace Simpson.NUCat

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

@[simp] theorem cat_id_toFun (x : C.carrier) : NUCat.Hom.toFun (𝟙 C) x = x := rfl

@[simp] theorem cat_comp_toFun (f : C ⟶ D) (g : D ⟶ E) (x : C.carrier) :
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

end Simpson.NUCat
