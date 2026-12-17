import GroupApproximation.Steiner.Defs
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.Order.Basic

set_option autoImplicit false

/-!
# Strict infinity-categories without identities

The definition is S. Henry, arXiv:1711.00744, Definition 1.1.1 (R. Street's one-sorted definition)
and A.5 for the categories without identities, axiom by axiom and in the same order.
-/

open CategoryTheory

namespace Simpson

universe u

/-- A strict infinity-category without identities. -/
structure NUCat where
  carrier : Type u
  str : InfCat carrier
  nonUnital : str.NonUnital

namespace NUCat

/-- Strict functors; they keep the dimension of every arrow (no arrow goes to an identity). -/
@[ext] structure Hom (C D : NUCat.{u}) where
  toFun : C.carrier → D.carrier
  map_src : ∀ n x, toFun (C.str.src n x) = D.str.src n (toFun x)
  map_tgt : ∀ n x, toFun (C.str.tgt n x) = D.str.tgt n (toFun x)
  map_comp : ∀ n x y h, ∃ h', toFun (C.str.comp n x y h) = D.str.comp n (toFun x) (toFun y) h'
  map_dim : ∀ n x, C.str.HasDim n x → D.str.HasDim n (toFun x)

/-- The identity functor. -/
def Hom.id (C : NUCat.{u}) : Hom C C where
  toFun x := x
  map_src _ _ := rfl
  map_tgt _ _ := rfl
  map_comp _ _ _ h := ⟨h, rfl⟩
  map_dim _ _ h := h

/-- First `f`, then `g`. -/
def Hom.comp {C D E : NUCat.{u}} (f : Hom C D) (g : Hom D E) : Hom C E where
  toFun x := g.toFun (f.toFun x)
  map_src n x := by rw [f.map_src, g.map_src]
  map_tgt n x := by rw [f.map_tgt, g.map_tgt]
  map_comp n x y h := by
    obtain ⟨h₁, e₁⟩ := f.map_comp n x y h
    obtain ⟨h₂, e₂⟩ := g.map_comp n _ _ h₁
    exact ⟨h₂, by rw [e₁, e₂]⟩
  map_dim n x h := g.map_dim n _ (f.map_dim n x h)

instance : Category.{u} NUCat.{u} where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp

/-- Two functors with the same values are equal. -/
theorem hom_ext {C D : NUCat.{u}} {f g : C ⟶ D} (h : ∀ x, f.toFun x = g.toFun x) : f = g :=
  Hom.ext (funext h)

@[simp] theorem id_toFun (C : NUCat.{u}) (x : C.carrier) : (𝟙 C : C ⟶ C).toFun x = x := rfl

@[simp] theorem comp_toFun {C D E : NUCat.{u}} (f : C ⟶ D) (g : D ⟶ E) (x : C.carrier) :
    (f ≫ g).toFun x = g.toFun (f.toFun x) := rfl

end NUCat

end Simpson
