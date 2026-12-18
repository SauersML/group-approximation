import GroupApproximation.StrictCat.Poly.Conjecture
import Mathlib.CategoryTheory.Localization.LocalizerMorphism
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.CategoryTheory.MorphismProperty.Retract
import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Quillen equivalences read in equivalent categories

The conjecture of S. Henry (arXiv:1807.02627, 6.4.1) speaks of the functor that the right adjoint of
a Quillen pair induces between two localizations. If the two categories are replaced by equivalent
ones, with the same fibrant objects and the same acyclic fibrations, then this functor remains an
equivalence (`ModelData.isLocalizedEquivalence_of_onFibrant`). So it is enough to refute the
conjecture for one version of the two categories.

The proof is a square of localizer morphisms. Two opposite sides are equivalences that keep and
reflect the maps to be inverted, so they induce equivalences of the localizations; this is in
Mathlib. If a third side does so too, then so does the fourth (`isLocalizedEquivalence_of_square`).
-/

set_option autoImplicit false

open CategoryTheory

namespace GeneralSimpson

/-! ## Squares of localizer morphisms -/

section Square

variable {C₁ C₂ D₁ D₂ : Type*} [Category* C₁] [Category* C₂] [Category* D₁] [Category* D₂]
  {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂} {V₁ : MorphismProperty D₁}
  {V₂ : MorphismProperty D₂}

/-- In a square of localizer morphisms that commutes up to isomorphism, if `E₁`, `E₂` and `Ψ` induce
equivalences of the localizations, then so does `Φ`. -/
theorem isLocalizedEquivalence_of_square (Φ : LocalizerMorphism W₁ W₂)
    (Ψ : LocalizerMorphism V₁ V₂) (E₁ : LocalizerMorphism W₁ V₁) (E₂ : LocalizerMorphism W₂ V₂)
    [E₁.IsLocalizedEquivalence] [E₂.IsLocalizedEquivalence] [Ψ.IsLocalizedEquivalence]
    (e : E₁.functor ⋙ Ψ.functor ≅ Φ.functor ⋙ E₂.functor) : Φ.IsLocalizedEquivalence := by
  have h₁ : ((E₁.functor ⋙ Ψ.functor) ⋙ V₂.Q).IsLocalization W₁ :=
    inferInstanceAs (((E₁.comp Ψ).functor ⋙ V₂.Q).IsLocalization W₁)
  have h₂ : (Φ.functor ⋙ E₂.functor ⋙ V₂.Q).IsLocalization W₁ :=
    Functor.IsLocalization.of_iso W₁
      (Functor.isoWhiskerRight e V₂.Q ≪≫ Functor.associator _ _ _)
  exact LocalizerMorphism.IsLocalizedEquivalence.of_isLocalization_of_isLocalization Φ
    (E₂.functor ⋙ V₂.Q)

end Square

/-! ## Equivalences restricted to full subcategories -/

section Restrict

variable {C D : Type*} [Category* C] [Category* D] {P : ObjectProperty C} {Q : ObjectProperty D}
  {W : MorphismProperty P.FullSubcategory} {V : MorphismProperty Q.FullSubcategory}

/-- A functor between two categories, restricted to full subcategories. It is a localizer morphism
if it keeps the maps to be inverted. -/
def restrict (F : C ⥤ D) (hP : ∀ X, Q (F.obj X) ↔ P X)
    (hW : ∀ ⦃X Y : P.FullSubcategory⦄ (p : X ⟶ Y),
      V ((Q.lift (P.ι ⋙ F) fun X => (hP X.obj).2 X.property).map p) ↔ W p) :
    LocalizerMorphism W V where
  functor := Q.lift (P.ι ⋙ F) fun X => (hP X.obj).2 X.property
  map _ _ p hp := (hW p).2 hp

/-- **An equivalence that keeps and reflects the objects of the two full subcategories and the maps
to be inverted induces an equivalence of the localizations.** -/
theorem isLocalizedEquivalence_restrict (F : C ⥤ D) [F.IsEquivalence]
    [Q.IsClosedUnderIsomorphisms] [V.RespectsIso] (hP : ∀ X, Q (F.obj X) ↔ P X)
    (hW : ∀ ⦃X Y : P.FullSubcategory⦄ (p : X ⟶ Y),
      V ((Q.lift (P.ι ⋙ F) fun X => (hP X.obj).2 X.property).map p) ↔ W p) :
    (restrict F hP hW).IsLocalizedEquivalence := by
  have h₁ : (restrict F hP hW).functor.Full :=
    inferInstanceAs (Q.lift (P.ι ⋙ F) fun X => (hP X.obj).2 X.property).Full
  have h₂ : (restrict F hP hW).functor.Faithful :=
    inferInstanceAs (Q.lift (P.ι ⋙ F) fun X => (hP X.obj).2 X.property).Faithful
  have h₃ : (restrict F hP hW).functor.EssSurj := ⟨fun Y =>
    ⟨⟨F.objPreimage Y.obj,
      (hP _).1 (Q.prop_of_iso (F.objObjPreimageIso Y.obj).symm Y.property)⟩,
      ⟨Q.isoMk (F.objObjPreimageIso Y.obj)⟩⟩⟩
  have h₄ : (restrict F hP hW).functor.IsEquivalence :=
    { faithful := h₂, full := h₁, essSurj := h₃ }
  have h₅ : (restrict F hP hW).IsInduced := ⟨by
    ext X Y p
    exact hW p⟩
  exact LocalizerMorphism.isLocalizedEquivalence_of_isInduced _

end Restrict

/-! ## The functor between the fibrant objects -/

namespace ModelData

variable {C D : Type*} [Category* C] [Category* D] (M : ModelData C) (N : ModelData D)

instance : M.Fibrant.IsClosedUnderIsomorphisms where
  of_iso e hX := by
    intro A B i hi f
    obtain ⟨g, hg⟩ := hX i hi (f ≫ e.inv)
    exact ⟨g ≫ e.hom, by rw [← Category.assoc, hg, Category.assoc, e.inv_hom_id, Category.comp_id]⟩

instance : M.acyclicFib.RespectsIso :=
  inferInstanceAs ((M.anodyne.rlp ⊓ M.cof.rlp).inverseImage M.Fibrant.ι).RespectsIso

variable {M N}

/-- **A Quillen equivalence, read in equivalent categories.** Let `A` and `B` be equivalences to the
categories of a Quillen pair, and let `Φ` be the right adjoint between the fibrant objects as it
looks before `A` and `B`. If the right adjoint induces an equivalence of the localizations, then so
does `Φ`. -/
theorem isLocalizedEquivalence_of_onFibrant {C₀ D₀ : Type*} [Category* C₀] [Category* D₀]
    {P : ObjectProperty C₀} {Q : ObjectProperty D₀} {W : MorphismProperty P.FullSubcategory}
    {V : MorphismProperty Q.FullSubcategory} {F : C ⥤ D} {G : D ⥤ C} {adj : F ⊣ G}
    {h : IsQuillenPair M N F G}
    (A : C₀ ⥤ C) [A.IsEquivalence] (hP : ∀ X, M.Fibrant (A.obj X) ↔ P X)
    (hW : ∀ ⦃X Y : P.FullSubcategory⦄ (p : X ⟶ Y),
      M.Fibration (A.map p.hom) ∧ M.cof.rlp (A.map p.hom) ↔ W p)
    (B : D₀ ⥤ D) [B.IsEquivalence] (hQ : ∀ X, N.Fibrant (B.obj X) ↔ Q X)
    (hV : ∀ ⦃X Y : Q.FullSubcategory⦄ (p : X ⟶ Y),
      N.Fibration (B.map p.hom) ∧ N.cof.rlp (B.map p.hom) ↔ V p)
    (Φ : LocalizerMorphism V W) (e : Q.ι ⋙ B ⋙ G ≅ Φ.functor ⋙ P.ι ⋙ A)
    (H : (onFibrant adj h).IsLocalizedEquivalence) : Φ.IsLocalizedEquivalence := by
  have h₁ : (restrict (V := M.acyclicFib) A hP hW).IsLocalizedEquivalence :=
    isLocalizedEquivalence_restrict A hP hW
  have h₂ : (restrict (V := N.acyclicFib) B hQ hV).IsLocalizedEquivalence :=
    isLocalizedEquivalence_restrict B hQ hV
  exact isLocalizedEquivalence_of_square Φ (onFibrant adj h)
    (restrict (V := N.acyclicFib) B hQ hV) (restrict (V := M.acyclicFib) A hP hW)
    (NatIso.ofComponents (fun X => M.Fibrant.isoMk (e.app X))
      fun f => ObjectProperty.hom_ext _ (e.hom.naturality f))

end ModelData

end GeneralSimpson
