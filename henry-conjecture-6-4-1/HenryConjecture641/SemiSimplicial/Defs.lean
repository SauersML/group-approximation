/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
public import Mathlib.CategoryTheory.LiftingProperties.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.CategoryTheory.Yoneda

/-!
# Semi-simplicial sets: boundaries, horns, Kan complexes, trivial fibrations

Definitions only, and the few facts that show that they say what they should. The semi-simplex
category, subfunctors and lifting properties are Mathlib's. The notions are those of S. Henry,
arXiv:1807.02650, 5.1.3, 5.2.1 and 5.5.

Horns are taken in all dimensions `n ≥ 1`, with both horns of the edge. In dimension 0 there is
none: it would ask for a map from the empty set to a point to be a horn inclusion.
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory Opposite

namespace HenryConjecture641.Lib

/-- Semi-simplicial sets: presheaves on finite ordinals and injective monotone maps. -/
abbrev SSSet := SemiSimplexCategoryᵒᵖ ⥤ Type

namespace SSSet

/-- The image of the vertex `x` under a face map. -/
def vert {k m : SemiSimplexCategory} (α : k ⟶ m) (x : Fin (k.len + 1)) : Fin (m.len + 1) :=
  SemiSimplexCategory.homEquiv α x

theorem vert_comp {k l m : SemiSimplexCategory} (α : k ⟶ l) (β : l ⟶ m) (x : Fin (k.len + 1)) :
    vert (α ≫ β) x = vert β (vert α x) :=
  congrArg (fun e : Fin (k.len + 1) ↪o Fin (m.len + 1) => e x)
    (SemiSimplexCategory.homEquiv_comp α β)

theorem vert_id {k : SemiSimplexCategory} (x : Fin (k.len + 1)) : vert (𝟙 k) x = x :=
  congrArg (fun e : Fin (k.len + 1) ↪o Fin (k.len + 1) => e x) (SemiSimplexCategory.homEquiv_id k)

theorem vert_strictMono {k m : SemiSimplexCategory} (α : k ⟶ m) : StrictMono (vert α) :=
  (SemiSimplexCategory.homEquiv α).strictMono

theorem hom_ext_vert {k m : SemiSimplexCategory} {α β : k ⟶ m} (h : ∀ x, vert α x = vert β x) :
    α = β :=
  SemiSimplexCategory.hom_ext (RelEmbedding.ext h)

/-- The standard simplex. -/
abbrev simplex (n : ℕ) : SSSet := yoneda.obj (SemiSimplexCategory.mk n)

theorem len_le {k m : SemiSimplexCategory} (α : k ⟶ m) : k.len ≤ m.len := by
  have h := Fintype.card_le_of_injective _ (vert_strictMono α).injective
  simpa using h

/-- The maps of a representable presheaf, in any category. -/
theorem yoneda_obj_map_apply.{v, u} {C : Type u} [Category.{v} C] {X : C} {k l : Cᵒᵖ}
    (f : k ⟶ l) (α : k.unop ⟶ X) : (yoneda.obj X).map f α = f.unop ≫ α := rfl

/-- The faces of a simplex of the standard simplex. The morphisms of the semi-simplex category are
irreducible, so this has to be used by rewriting and not by unfolding. It is proved for all
categories first, where there is nothing to unfold. -/
theorem simplex_map {n : ℕ} {k l : SemiSimplexCategoryᵒᵖ} (f : k ⟶ l)
    (α : k.unop ⟶ SemiSimplexCategory.mk n) : (simplex n).map f α = f.unop ≫ α :=
  yoneda_obj_map_apply (C := SemiSimplexCategory) (X := SemiSimplexCategory.mk n) f α

/-- The faces of a simplex of a subfunctor. -/
theorem toFunctor_map_val {X : SSSet} (G : Subfunctor X) {k l : SemiSimplexCategoryᵒᵖ} (f : k ⟶ l)
    (a : G.toFunctor.obj k) : (G.toFunctor.map f a).1 = X.map f a.1 := rfl

/-- The faces of the simplex of dimension below `n`. -/
def boundarySub (n : ℕ) : Subfunctor (simplex n) where
  obj k := {_α | k.unop.len < n}
  map f _ h := lt_of_le_of_lt (len_le f.unop) h

/-- The faces of the simplex that leave out some vertex in `J`. -/
def avoiding (n : ℕ) (J : Set (Fin (n + 1))) : Subfunctor (simplex n) where
  obj k := {α | ∃ i ∈ J, ∀ x, vert (k := k.unop) (m := ⟨n⟩) α x ≠ i}
  map := by
    rintro k l f α ⟨i, hi, h⟩
    refine ⟨i, hi, fun x hx => h (vert f.unop x) ?_⟩
    have e : vert (k := l.unop) (m := ⟨n⟩) (f.unop ≫ α) x =
        vert (k := l.unop) (m := ⟨n⟩) ((simplex n).map f α) x :=
      congrArg (fun γ : l.unop ⟶ SemiSimplexCategory.mk n => vert γ x) (simplex_map f α).symm
    exact ((vert_comp (m := ⟨n⟩) f.unop α x).symm.trans e).trans hx

/-- The boundary of the simplex. -/
def boundary (n : ℕ) : SSSet := (boundarySub n).toFunctor

/-- The inclusion of the boundary. -/
def boundaryι (n : ℕ) : boundary n ⟶ simplex n := (boundarySub n).ι

/-- The horn: the faces that leave out some vertex other than `k`. -/
def horn (n : ℕ) (k : Fin (n + 1)) : SSSet := (avoiding n {i | i ≠ k}).toFunctor

/-- The inclusion of the horn. -/
def hornι (n : ℕ) (k : Fin (n + 1)) : horn n k ⟶ simplex n := (avoiding n {i | i ≠ k}).ι

/-- Kan complexes: every horn of dimension `n + 1 ≥ 1` can be filled. -/
def Kan : ObjectProperty SSSet := fun X =>
  ∀ (n : ℕ) (k : Fin (n + 2)) (f : horn (n + 1) k ⟶ X), ∃ g, hornι (n + 1) k ≫ g = f

/-- Trivial fibrations: the right lifting property against the inclusions of the boundaries, in all
dimensions. For `n = 0` this says that every vertex has a preimage. -/
def TrivFib {X Y : SSSet} (p : X ⟶ Y) : Prop := ∀ n, HasLiftingProperty (boundaryι n) p

/-- The trivial fibrations between Kan complexes. -/
def trivFib : MorphismProperty Kan.FullSubcategory := fun _ _ p => TrivFib p.hom

/-- The inclusion of the facet opposite to the vertex `i`. -/
def coface {n : ℕ} (i : Fin (n + 2)) :
    SemiSimplexCategory.mk n ⟶ SemiSimplexCategory.mk (n + 1) :=
  SemiSimplexCategory.homEquiv.symm (Fin.succAboveOrderEmb i)

theorem vert_coface {n : ℕ} (i : Fin (n + 2)) (x : Fin (n + 1)) :
    vert (coface i) x = i.succAbove x :=
  congrArg (fun e : Fin (n + 1) ↪o Fin (n + 2) => e x)
    (SemiSimplexCategory.homEquiv.apply_symm_apply (Fin.succAboveOrderEmb i))

/-- The facet of `x` opposite to the vertex `i`. -/
def face (X : SSSet) {n : ℕ} (i : Fin (n + 2)) (x : X.obj (op ⟨n + 1⟩)) : X.obj (op ⟨n⟩) :=
  X.map (coface i).op x

/-- The coboundary of a cochain with coefficients in `A`: the alternating sum over the facets. -/
def δ {X : SSSet} {A : Type*} [AddCommGroup A] (n : ℕ) :
    (X.obj (op ⟨n⟩) → A) →+ (X.obj (op ⟨n + 1⟩) → A) where
  toFun c := fun x => ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • c (X.face i x)
  map_zero' := funext fun _ => Finset.sum_eq_zero fun _ _ => zsmul_zero _
  map_add' c c' := funext fun x =>
    (Finset.sum_congr (s₁ := Finset.univ) rfl fun (i : Fin (n + 2)) _ =>
      zsmul_add (c (X.face i x)) (c' (X.face i x)) ((-1 : ℤ) ^ (i : ℕ))).trans
        Finset.sum_add_distrib

theorem δ_apply {X : SSSet} {A : Type*} [AddCommGroup A] (n : ℕ) (c : X.obj (op ⟨n⟩) → A)
    (x : X.obj (op ⟨n + 1⟩)) :
    δ n c x = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • c (X.face i x) := rfl

end SSSet

end HenryConjecture641.Lib
