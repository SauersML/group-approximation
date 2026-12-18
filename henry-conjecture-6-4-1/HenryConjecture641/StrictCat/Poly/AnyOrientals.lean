/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.Poly.OrientalsUnique
public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# It is enough to treat one functor of the orientals

The theorem of this package speaks about every functor `O` that satisfies `IsOrientals`. Two such
functors are isomorphic (`IsOrientals.iso`). Here it is proved that being a Quillen pair and being a
Quillen equivalence don't change if `O` is replaced by an isomorphic functor. So the statement
follows from the same statement for one `O`.

* `ModelData.IsQuillenPair.of_iso`, `ModelData.IsQuillenEquivalence.of_iso`: adjunctions with
  isomorphic right adjoints, for any two categories with two classes of maps.
* `exists_isRightAdjoint_of_iso`: the same for the functors `R O`.
* `inclusion_not_quillenEquivalence_of`: from one functor of the orientals to the full statement.
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory

namespace HenryConjecture641

universe u

/-! ## Localized equivalences -/

/-- If one of two isomorphic functors induces an equivalence of the localizations, so does the
other. -/
theorem isLocalizedEquivalence_of_iso {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂} {Φ Ψ : LocalizerMorphism W₁ W₂}
    (e : Φ.functor ≅ Ψ.functor) (h : Φ.IsLocalizedEquivalence) : Ψ.IsLocalizedEquivalence := by
  letI : CatCommSq Ψ.functor W₁.Q W₂.Q (Φ.localizedFunctor W₁.Q W₂.Q) :=
    ⟨Functor.isoWhiskerRight e.symm W₂.Q ≪≫
      CatCommSq.iso Φ.functor W₁.Q W₂.Q (Φ.localizedFunctor W₁.Q W₂.Q)⟩
  haveI := h.isEquivalence
  exact LocalizerMorphism.IsLocalizedEquivalence.mk' Ψ W₁.Q W₂.Q (Φ.localizedFunctor W₁.Q W₂.Q)

/-! ## Quillen pairs and Quillen equivalences -/

namespace ModelData

variable {C D : Type*} [Category* C] [Category* D] {M : ModelData C} {N : ModelData D}
  {F F' : C ⥤ D} {G G' : D ⥤ C}

/-- An adjunction whose right adjoint is isomorphic to that of a Quillen pair is a Quillen pair. -/
theorem IsQuillenPair.of_iso [N.cof.RespectsIso] (h : IsQuillenPair M N F G) (adj : F ⊣ G)
    (adj' : F' ⊣ G') (β : G ≅ G') : IsQuillenPair M N F' G' := by
  let α : F ≅ F' := (adj.ofNatIsoRight β).leftAdjointUniq adj'
  refine ⟨fun A B i hi => ?_, fun X hX _ _ i hi f => ?_, fun X Y p hX hY hp _ _ i hi => ?_⟩
  · exact (N.cof.arrow_mk_iso_iff (Arrow.isoMk' (F.map i) (F'.map i) (α.app A) (α.app B)
      (α.hom.naturality i).symm)).1 (h.cof i hi)
  · obtain ⟨g, hg⟩ := h.fibrant X hX i hi (f ≫ β.inv.app X)
    refine ⟨g ≫ β.hom.app X, ?_⟩
    rw [← Category.assoc, hg, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  · have e : G'.map p = β.inv.app X ≫ G.map p ≫ β.hom.app Y := by
      rw [β.hom.naturality, Iso.inv_hom_id_app_assoc]
    haveI : HasLiftingProperty i (G.map p) := h.fib p hX hY hp i hi
    rw [e]
    infer_instance

/-- The two right adjoints, as functors between the fibrant objects, are isomorphic. -/
def onFibrantIso (adj : F ⊣ G) (h : IsQuillenPair M N F G) (adj' : F' ⊣ G')
    (h' : IsQuillenPair M N F' G') (β : G ≅ G') :
    (onFibrant adj h).functor ≅ (onFibrant adj' h').functor :=
  NatIso.ofComponents (fun X => M.Fibrant.isoMk (β.app X.obj))
    fun f => M.Fibrant.hom_ext (β.hom.naturality f.hom)

/-- An adjunction whose right adjoint is isomorphic to that of a Quillen equivalence is a Quillen
equivalence. -/
theorem IsQuillenEquivalence.of_iso [N.cof.RespectsIso] {adj : F ⊣ G} {adj' : F' ⊣ G'}
    (β : G ≅ G') (H : IsQuillenEquivalence M N adj) : IsQuillenEquivalence M N adj' := by
  obtain ⟨h, hloc⟩ := H
  have h' : IsQuillenPair M N F' G' := h.of_iso adj adj' β
  exact ⟨h', isLocalizedEquivalence_of_iso (onFibrantIso adj h adj' h' β) hloc⟩

end ModelData

/-! ## Cofibrations of polygraphs -/

/-- The cofibrations of polygraphs, the monomorphisms, don't change under isomorphisms of maps. -/
instance Polygraph.respectsIso_cof : (Polygraph.modelData.{u}).cof.RespectsIso :=
  inferInstanceAs (MorphismProperty.monomorphisms Polygraph.{u}).RespectsIso

/-! ## The functors of the orientals -/

variable {O O' : SemiSimplexCategory ⥤ Polygraph.{0}}

/-- Isomorphic functors `O` give isomorphic functors `R O`. -/
def isoR (e : O ≅ O') : R O ≅ R O' :=
  Functor.isoWhiskerLeft yoneda
    ((Functor.whiskeringLeft SemiSimplexCategoryᵒᵖ Polygraph.{0}ᵒᵖ Type).mapIso (NatIso.op e.symm))

/-- **Nothing in the statement changes if `O` is replaced by an isomorphic functor.** -/
theorem exists_isRightAdjoint_of_iso (e : O ≅ O') [(R O).IsRightAdjoint] :
    ∃ _ : (R O').IsRightAdjoint,
      (ModelData.IsQuillenPair SSSet.modelData Polygraph.modelData (R O).leftAdjoint (R O) →
        ModelData.IsQuillenPair SSSet.modelData Polygraph.modelData (R O').leftAdjoint (R O')) ∧
      (Conjecture641 O' → Conjecture641 O) := by
  haveI h' : (R O').IsRightAdjoint := Functor.isRightAdjoint_of_iso (isoR e)
  exact ⟨h', fun h => h.of_iso (Adjunction.ofIsRightAdjoint (R O))
      (Adjunction.ofIsRightAdjoint (R O')) (isoR e),
    fun H => ModelData.IsQuillenEquivalence.of_iso (isoR e).symm H⟩

/-- **From one functor of the orientals to all.** -/
theorem inclusion_not_quillenEquivalence_of
    {c : ∀ n : SemiSimplexCategory, (O.obj n).cat.carrier → Table n.len} (hO : IsOrientals O c)
    (h : ∃ _ : (R O).IsRightAdjoint,
      ModelData.IsQuillenPair SSSet.modelData Polygraph.modelData (R O).leftAdjoint (R O) ∧
        ¬ Conjecture641 O) :
    (∃ O c, IsOrientals O c) ∧
      ∀ O c, IsOrientals O c → ∃ _ : (R O).IsRightAdjoint,
        ModelData.IsQuillenPair SSSet.modelData Polygraph.modelData (R O).leftAdjoint (R O) ∧
          ¬ Conjecture641 O := by
  obtain ⟨_, hQ, hN⟩ := h
  refine ⟨⟨O, c, hO⟩, fun O' c' hO' => ?_⟩
  obtain ⟨h', h₁, h₂⟩ := exists_isRightAdjoint_of_iso (hO.iso hO')
  exact ⟨h', h₁ hQ, fun H => hN (h₂ H)⟩

end HenryConjecture641
