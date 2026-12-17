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

/-- S. Henry, arXiv:1711.00744, Definition 1.1.1. `src k`, `tgt k` are `pi_k^-`, `pi_k^+`, and
`comp n x y h` is `x #_n y`, which exists exactly if `pi_n^+ x = pi_n^- y`. -/
structure InfCat (X : Type u) where
  src : ℕ → X → X
  tgt : ℕ → X → X
  comp : (n : ℕ) → (x y : X) → tgt n x = src n y → X
  exists_dim : ∀ x, ∃ n, src n x = x ∧ tgt n x = x
  src_src_lt : ∀ {n m} x, n < m → src n (src m x) = src n x
  src_tgt_lt : ∀ {n m} x, n < m → src n (tgt m x) = src n x
  tgt_src_lt : ∀ {n m} x, n < m → tgt n (src m x) = tgt n x
  tgt_tgt_lt : ∀ {n m} x, n < m → tgt n (tgt m x) = tgt n x
  src_src_ge : ∀ {n m} x, m ≤ n → src n (src m x) = src m x
  src_tgt_ge : ∀ {n m} x, m ≤ n → src n (tgt m x) = tgt m x
  tgt_src_ge : ∀ {n m} x, m ≤ n → tgt n (src m x) = src m x
  tgt_tgt_ge : ∀ {n m} x, m ≤ n → tgt n (tgt m x) = tgt m x
  src_comp_self : ∀ n x (h : tgt n (src n x) = src n x), comp n (src n x) x h = x
  comp_tgt_self : ∀ n x (h : tgt n x = src n (tgt n x)), comp n x (tgt n x) h = x
  src_comp : ∀ n x y h, src n (comp n x y h) = src n x
  tgt_comp : ∀ n x y h, tgt n (comp n x y h) = tgt n y
  src_comp_gt : ∀ {n k} x y h, n < k → ∃ h', src k (comp n x y h) = comp n (src k x) (src k y) h'
  tgt_comp_gt : ∀ {n k} x y h, n < k → ∃ h', tgt k (comp n x y h) = comp n (tgt k x) (tgt k y) h'
  assoc : ∀ n x y z h₁ h₂, ∃ h₃ h₄, comp n x (comp n y z h₁) h₂ = comp n (comp n x y h₃) z h₄
  assoc' : ∀ n x y z h₃ h₄, ∃ h₁ h₂, comp n (comp n x y h₃) z h₄ = comp n x (comp n y z h₁) h₂
  interchange : ∀ {k n} x y z w h₁ h₂ h₃, k < n → ∃ h₄ h₅ h₆,
    comp k (comp n x y h₁) (comp n z w h₂) h₃ = comp n (comp k x z h₄) (comp k y w h₅) h₆

/-- `x` has dimension exactly `n`. -/
def InfCat.HasDim {X : Type u} (C : InfCat X) (n : ℕ) (x : X) : Prop :=
  C.src n x = x ∧ ∀ m < n, C.src m x ≠ x

/-- S. Henry, arXiv:1711.00744, A.5. -/
structure InfCat.NonUnital {X : Type u} (C : InfCat X) : Prop where
  src_dim : ∀ n m x, C.HasDim m x → n < m → C.HasDim n (C.src n x)
  tgt_dim : ∀ n m x, C.HasDim m x → n < m → C.HasDim n (C.tgt n x)
  comp_dim : ∀ k n m x y h, C.HasDim n x → C.HasDim m y → C.HasDim (max n m) (C.comp k x y h)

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
