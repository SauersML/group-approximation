/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.CatMathlib
public import Mathlib.CategoryTheory.Localization.LocalizerMorphism

/-!
Morphisms of a localized category as roofs `X ← E → Y`.

Let `W` be a class of morphisms that contains the identities, is closed under composition, and can
be pulled back along every morphism. Then every morphism of the localization `C[W⁻¹]` is the inverse
of one morphism in `W`, followed by one morphism of `C`. Two parallel morphisms of `C` that become
equal after a morphism of `W` need not be equal before one, so this is less than a calculus of
fractions; only the existence of roofs is claimed.

`exists_roof` is the form in which it is used: a functor that induces an equivalence of the
localized categories hits every morphism, up to a roof.
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory

namespace HenryConjecture641.Lib

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

section Roofs

variable {C : Type u₁} [Category.{v₁} C]

/-- Morphisms of `W` can be pulled back along every morphism. Nothing is asked about uniqueness. -/
def HasPull (W : MorphismProperty C) : Prop :=
  ∀ {X Y Z : C} (f : X ⟶ Z) (p : Y ⟶ Z), W p →
    ∃ (P : C) (p' : P ⟶ X) (f' : P ⟶ Y), W p' ∧ p' ≫ f = f' ≫ p

/-- `g` is the inverse of a morphism `p` in `W`, followed by a morphism `q` of `C`. -/
def IsRoof (W : MorphismProperty C) {X Y : C} (g : W.Q.obj X ⟶ W.Q.obj Y) : Prop :=
  ∃ (E : C) (p : E ⟶ X) (q : E ⟶ Y), W p ∧ W.Q.map p ≫ g = W.Q.map q

variable {W : MorphismProperty C}

theorem IsRoof.of_map [W.IsMultiplicative] {X Y : C} (f : X ⟶ Y) : IsRoof W (W.Q.map f) :=
  ⟨X, 𝟙 X, f, W.id_mem X, by rw [← W.Q.map_comp, Category.id_comp]⟩

theorem IsRoof.of_inv {X Y : C} (w : X ⟶ Y) (hw : W w) :
    IsRoof W (Localization.Construction.wIso w hw).inv :=
  ⟨X, w, 𝟙 X, hw, by
    have h := (Localization.Construction.wIso w hw).hom_inv_id
    rw [Localization.Construction.wIso_hom] at h
    exact h.trans (W.Q.map_id X).symm⟩

theorem IsRoof.comp [W.IsMultiplicative] (pull : HasPull W) {X Y Z : C}
    {g : W.Q.obj X ⟶ W.Q.obj Y} {g' : W.Q.obj Y ⟶ W.Q.obj Z} (h : IsRoof W g)
    (h' : IsRoof W g') : IsRoof W (g ≫ g') := by
  obtain ⟨E, p, q, hp, e⟩ := h
  obtain ⟨E', p', q', hp', e'⟩ := h'
  obtain ⟨P, r, s, hr, sq⟩ := pull q p' hp'
  refine ⟨P, r ≫ p, s ≫ q', W.comp_mem r p hr hp, ?_⟩
  calc W.Q.map (r ≫ p) ≫ g ≫ g'
      = W.Q.map r ≫ (W.Q.map p ≫ g) ≫ g' := by
        rw [W.Q.map_comp, Category.assoc, Category.assoc]
    _ = W.Q.map (r ≫ q) ≫ g' := by rw [e, ← Category.assoc, ← W.Q.map_comp]
    _ = W.Q.map s ≫ W.Q.map p' ≫ g' := by rw [sq, W.Q.map_comp, Category.assoc]
    _ = W.Q.map (s ≫ q') := by rw [e', ← W.Q.map_comp]

/-- `IsRoof` as a property of all morphisms of the localization. Its objects are those of `C`, and
the equations `W.Q.obj X = A` say which. -/
def roofs (W : MorphismProperty C) : MorphismProperty W.Localization := fun A B g =>
  ∀ (X Y : C) (hX : W.Q.obj X = A) (hY : W.Q.obj Y = B),
    IsRoof W (eqToHom hX ≫ g ≫ eqToHom hY.symm)

theorem cast_self {D : Type u₂} [Category.{v₂} D] {A B : D} (hA : A = A) (hB : B = B)
    (g : A ⟶ B) : eqToHom hA ≫ g ≫ eqToHom hB = g := by
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]

theorem obj_inj {X Y : C} (h : W.Q.obj X = W.Q.obj Y) : X = Y :=
  (Localization.Construction.objEquiv W).injective
    ((Localization.Construction.objEquiv_apply W X).trans
      (h.trans (Localization.Construction.objEquiv_apply W Y).symm))

theorem obj_surj (A : W.Localization) : ∃ X : C, W.Q.obj X = A :=
  ⟨(Localization.Construction.objEquiv W).symm A,
    Localization.Construction.objEquiv_apply_symm_apply W A⟩

theorem roofs_iff {X Y : C} (g : W.Q.obj X ⟶ W.Q.obj Y) : roofs W g ↔ IsRoof W g := by
  constructor
  · intro h
    have h := h X Y rfl rfl
    rwa [cast_self] at h
  · intro h X' Y' hX hY
    obtain rfl := obj_inj hX
    obtain rfl := obj_inj hY
    rwa [cast_self]

/-- **Every morphism of the localization is a roof.** -/
theorem isRoof [W.IsMultiplicative] (pull : HasPull W) {X Y : C}
    (g : W.Q.obj X ⟶ W.Q.obj Y) : IsRoof W g := by
  have : (roofs W).IsStableUnderComposition := ⟨fun {A B D} f g hf hg => by
    obtain ⟨X, rfl⟩ := obj_surj A
    obtain ⟨Y, rfl⟩ := obj_surj B
    obtain ⟨Z, rfl⟩ := obj_surj D
    exact (roofs_iff (X := X) (Y := Z) (f ≫ g)).2 (IsRoof.comp pull
      ((roofs_iff (X := X) (Y := Y) f).1 hf) ((roofs_iff (X := Y) (Y := Z) g).1 hg))⟩
  have top : roofs W = ⊤ := Localization.Construction.morphismProperty_eq_top (roofs W)
    (fun _ _ f => (roofs_iff _).2 (.of_map f)) (fun _ _ w hw => (roofs_iff _).2 (.of_inv w hw))
  refine (roofs_iff g).1 ?_
  rw [top]
  exact MorphismProperty.top_apply g

end Roofs

section Transfer

variable {C₁ : Type u₁} {C₂ : Type u₂} [Category.{v₁} C₁] [Category.{v₂} C₂]

/-- A full functor `G` between categories under `C₁` and `C₂`, compatible with `F` up to an
isomorphism `a`: a roof for `G`'s preimage gives a roof for `f`. -/
theorem roof_of_full {D₁ : Type u₃} {D₂ : Type u₄} [Category.{v₃} D₁] [Category.{v₄} D₂]
    (W₁ : MorphismProperty C₁) (L₁ : C₁ ⥤ D₁) (L₂ : C₂ ⥤ D₂) (F : C₁ ⥤ C₂) (G : D₁ ⥤ D₂) [G.Full]
    (a : ∀ X, L₂.obj (F.obj X) ≅ G.obj (L₁.obj X))
    (nat : ∀ {X Y : C₁} (u : X ⟶ Y), L₂.map (F.map u) ≫ (a Y).hom = (a X).hom ≫ G.map (L₁.map u))
    {X Y : C₁} (roof : ∀ g : L₁.obj X ⟶ L₁.obj Y,
      ∃ (E : C₁) (p : E ⟶ X) (q : E ⟶ Y), W₁ p ∧ L₁.map p ≫ g = L₁.map q)
    (f : F.obj X ⟶ F.obj Y) :
    ∃ (E : C₁) (p : E ⟶ X) (q : E ⟶ Y), W₁ p ∧ L₂.map (F.map q) = L₂.map (F.map p ≫ f) := by
  obtain ⟨g, hg⟩ := G.map_surjective ((a X).inv ≫ L₂.map f ≫ (a Y).hom)
  obtain ⟨E, p, q, hp, h⟩ := roof g
  refine ⟨E, p, q, hp, ?_⟩
  have key : L₂.map (F.map q) ≫ (a Y).hom = L₂.map (F.map p ≫ f) ≫ (a Y).hom := by
    rw [nat q, ← h, G.map_comp, hg, ← Category.assoc, ← nat p, L₂.map_comp, Category.assoc,
      Category.assoc, ← Category.assoc (a X).hom, (a X).hom_inv_id, Category.id_comp]
  have key := congrArg (· ≫ (a Y).inv) key
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using key

/-- **A functor that is an equivalence after localization hits every morphism up to a roof.** -/
theorem exists_roof {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂} [W₁.IsMultiplicative]
    (pull : ∀ {X Y Z : C₁} (f : X ⟶ Z) (p : Y ⟶ Z), W₁ p →
      ∃ (P : C₁) (p' : P ⟶ X) (f' : P ⟶ Y), W₁ p' ∧ p' ≫ f = f' ≫ p)
    (Φ : LocalizerMorphism W₁ W₂) [Φ.IsLocalizedEquivalence] {X Y : C₁}
    (f : Φ.functor.obj X ⟶ Φ.functor.obj Y) :
    ∃ (E : C₁) (p : E ⟶ X) (q : E ⟶ Y), W₁ p ∧
      W₂.Q.map (Φ.functor.map q) = W₂.Q.map (Φ.functor.map p ≫ f) := by
  have : (Φ.localizedFunctor W₁.Q W₂.Q).IsEquivalence :=
    LocalizerMorphism.IsLocalizedEquivalence.isEquivalence
  let e := CatCommSq.iso Φ.functor W₁.Q W₂.Q (Φ.localizedFunctor W₁.Q W₂.Q)
  exact roof_of_full W₁ W₁.Q W₂.Q Φ.functor (Φ.localizedFunctor W₁.Q W₂.Q) (fun X => e.app X)
    (fun u => e.hom.naturality u) (fun g => isRoof @pull g) f

end Transfer

/-! ## The case of trivial fibrations between fibrant categories -/

namespace NUCat

instance : trivFib.{u₁}.IsMultiplicative where
  id_mem X := TrivFib.id X.obj
  comp_mem _ _ hf hg := TrivFib.comp hf hg

/-- Trivial fibrations between fibrant objects can be pulled back, by `pb`. -/
theorem trivFib_pull : HasPull trivFib.{u₁} := fun {X _ _} f p hp =>
  ⟨⟨pb f.hom p.hom, fibrant_pb hp X.property⟩, ObjectProperty.homMk (pbFst f.hom p.hom),
    ObjectProperty.homMk (pbSnd f.hom p.hom), TrivFib.pullback hp,
    ObjectProperty.hom_ext _ (pb_square f.hom p.hom)⟩

/-- `exists_roof` for categories without identities. -/
theorem exists_roof {C₂ : Type u₂} [Category.{v₂} C₂] {W₂ : MorphismProperty C₂}
    (Φ : LocalizerMorphism trivFib.{u₁} W₂) [Φ.IsLocalizedEquivalence]
    {X Y : fibrant.{u₁}.FullSubcategory} (f : Φ.functor.obj X ⟶ Φ.functor.obj Y) :
    ∃ (E : fibrant.{u₁}.FullSubcategory) (p : E ⟶ X) (q : E ⟶ Y), TrivFib p.hom ∧
      W₂.Q.map (Φ.functor.map q) = W₂.Q.map (Φ.functor.map p ≫ f) :=
  HenryConjecture641.Lib.exists_roof trivFib_pull Φ f

end NUCat

end HenryConjecture641.Lib
