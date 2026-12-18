/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.Poly.BridgePoly
public import HenryConjecture641.StrictCat.Poly.BridgeSSet
public import HenryConjecture641.StrictCat.Poly.LeftAdjoint
public import HenryConjecture641.StrictCat.Poly.NerveKeeps
public import HenryConjecture641.StrictCat.Poly.PolyNotAnEquivalence
public import Mathlib.CategoryTheory.ObjectProperty.Equivalence

/-!
# A Quillen pair and no Quillen equivalence, for the orientals of the library

For the functor `orientals` of the orientals, as polygraphs in the sense of `Defs.lean`:

* `isRightAdjoint_R`: the functor `R orientals`, `X ↦ Hom(O_n, X)`, is a right adjoint;
* `isQuillenPair_R`: it and its left adjoint are a Quillen pair;
* `not_quillenEquivalence_orientals`: they are not a Quillen equivalence. S. Henry, arXiv:1807.02627, Conjecture
  6.4.1, first form, asks for one.

All three are proved in the library for its own definitions (`LeftAdjoint.lean`, `NerveKeeps.lean`,
`PolyNotAnEquivalence.lean`), and are carried over here. `R orientals` is the nerve of the library
after an equivalence of categories (`nerveIso`). For the last point, the functor between the fibrant
objects is composed with two equivalences that keep and reflect the acyclic fibrations.
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory

namespace HenryConjecture641

/-! ## The functor `R` is the nerve of the library -/

/-- Maps from an oriental, in the statement and in the library. -/
def orientalHomEquiv (k : SemiSimplexCategory) (Z : Lib.Polygraph.{0}) :
    (Polygraph.ofLib.obj (Lib.Polygraph.orientals.obj k) ⟶ Polygraph.ofLib.obj Z) ≃
      (Lib.Polygraph.orientals.obj k ⟶ Z) where
  toFun f := Polygraph.toLib.map f
  invFun f := Polygraph.ofLib.map f
  left_inv _ := rfl
  right_inv _ := rfl

/-- **`R orientals` is the nerve of polygraphs.** -/
def nerveIso : Polygraph.ofLib.{0} ⋙ R orientals ≅ Lib.Polygraph.nerve :=
  NatIso.ofComponents
    (fun Z => (NatIso.ofComponents (fun k => (orientalHomEquiv k.unop Z).toIso)
      fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl :
        (Polygraph.ofLib.{0} ⋙ R orientals).obj Z ≅ Lib.Polygraph.nerve.obj Z))
    fun _ => NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

/-- **The inclusion of semi-simplicial sets into polygraphs exists.** -/
theorem isRightAdjoint_R : (R orientals).IsRightAdjoint := by
  have h₁ : Polygraph.ofLib.{0}.IsEquivalence := Polygraph.libEquiv.{0}.isEquivalence_functor
  have h₂ : (Polygraph.ofLib.{0} ⋙ R orientals).IsRightAdjoint :=
    Functor.isRightAdjoint_of_iso nerveIso.symm
  exact (Functor.isRightAdjoint_comp_iff_right Polygraph.ofLib.{0} (R orientals)).1 h₂

/-! ## The Quillen pair -/

/-- **The inclusion and `R orientals` are a Quillen pair.** -/
theorem isQuillenPair_R [(R orientals).IsRightAdjoint] :
    ModelData.IsQuillenPair SSSet.modelData Polygraph.modelData.{0} (R orientals).leftAdjoint
      (R orientals) where
  cof A B i hi := by
    have : Mono i := hi
    let adj₁ : Polygraph.toLib.{0} ⊣ Polygraph.ofLib.{0} :=
      Polygraph.libEquiv.{0}.symm.toAdjunction
    let adj₂ : (R orientals).leftAdjoint ⋙ Polygraph.toLib.{0} ⊣
        Polygraph.ofLib.{0} ⋙ R orientals :=
      (Adjunction.ofIsRightAdjoint (R orientals)).comp adj₁
    exact (Polygraph.mono_iff_cofibration ((R orientals).leftAdjoint.map i)).2
      (Lib.Polygraph.cofibration_map_of_mono (adj₂.ofNatIsoRight nerveIso) i)
  fibrant X hX := by
    have h₁ : Lib.SSSet.Kan (Lib.Polygraph.nerve.obj (Polygraph.toLib.obj X)) :=
      Lib.Polygraph.kan_nerve ((Polygraph.fibrant_toLib_iff X).2 hX)
    exact SSSet.modelData.fibrant_of_iso (nerveIso.symm.app (Polygraph.toLib.obj X))
      (SSSet.fibrant_iff_kan.2 h₁)
  fib X Y p _ _ hp := by
    have h₁ : SSSet.modelData.anodyne.rlp
        (Lib.Polygraph.nerve.map (Polygraph.toLib.map p)) :=
      SSSet.fibration_of_horns (Lib.Polygraph.kanFib_nerve (Polygraph.fibration_toLib hp))
    exact (SSSet.modelData.anodyne.rlp.arrow_mk_iso_iff
      (Arrow.isoOfNatIso nerveIso.symm (Arrow.mk (Polygraph.toLib.map p)))).1 h₁

/-! ## The fibrant objects -/

/-- The fibrant polygraphs of the library as fibrant polygraphs in the sense of the statement. -/
abbrev fibrantFunctor : Lib.Polygraph.fibrant.{0}.FullSubcategory ⥤
    Polygraph.modelData.{0}.Fibrant.FullSubcategory :=
  Polygraph.modelData.{0}.Fibrant.lift (Lib.Polygraph.fibrant.{0}.ι ⋙ Polygraph.ofLib)
    fun X => Polygraph.fibrant_ofLib X.property

/-- It takes acyclic fibrations to acyclic fibrations. -/
def fibrantOfLib :
    LocalizerMorphism Lib.Polygraph.acyclicFib.{0} Polygraph.modelData.{0}.acyclicFib where
  functor := fibrantFunctor
  map _ _ _ hp := Polygraph.acyclicFib_ofLib hp

/-- It is an equivalence that keeps and reflects acyclic fibrations. -/
theorem isLocalizedEquivalence_fibrantOfLib : fibrantOfLib.IsLocalizedEquivalence := by
  have h₁ : Polygraph.ofLib.{0}.IsEquivalence := Polygraph.libEquiv.{0}.isEquivalence_functor
  have h₂ : fibrantFunctor.EssSurj := ⟨fun Y =>
    ⟨⟨Polygraph.toLib.obj Y.obj, (Polygraph.fibrant_toLib_iff Y.obj).2 Y.property⟩,
      ⟨Iso.refl Y⟩⟩⟩
  have h₃ : fibrantFunctor.IsEquivalence := { }
  have h₄ : fibrantOfLib.functor.IsEquivalence := h₃
  refine LocalizerMorphism.IsLocalizedEquivalence.of_equivalence fibrantOfLib fun X Y p hp => ?_
  exact ⟨⟨Polygraph.toLib.obj X.obj, (Polygraph.fibrant_toLib_iff X.obj).2 X.property⟩,
    ⟨Polygraph.toLib.obj Y.obj, (Polygraph.fibrant_toLib_iff Y.obj).2 Y.property⟩,
    ObjectProperty.homMk (Polygraph.toLib.map p.hom), Polygraph.acyclicFib_toLib hp.2,
    ⟨Iso.refl (Arrow.mk p)⟩⟩

theorem fibrant_le_kan : SSSet.modelData.Fibrant ≤ Lib.SSSet.Kan :=
  fun _ h => SSSet.fibrant_iff_kan.1 h

theorem kan_le_fibrant : Lib.SSSet.Kan ≤ SSSet.modelData.Fibrant :=
  fun _ h => SSSet.fibrant_iff_kan.2 h

/-- The fibrant semi-simplicial sets as Kan complexes. -/
def fibrantToKan : LocalizerMorphism SSSet.modelData.acyclicFib Lib.SSSet.trivFib where
  functor := ObjectProperty.ιOfLE fibrant_le_kan
  map _ _ _ hp := SSSet.trivFib_of_rlp hp.2

/-- This too is an equivalence that keeps and reflects acyclic fibrations. -/
theorem isLocalizedEquivalence_fibrantToKan : fibrantToKan.IsLocalizedEquivalence := by
  have h₁ : (ObjectProperty.ιOfLE fibrant_le_kan).IsEquivalence :=
    (ObjectProperty.isEquivalence_ιOfLE_iff fibrant_le_kan).2
      (kan_le_fibrant.trans (ObjectProperty.le_isoClosure _))
  have h₂ : fibrantToKan.functor.IsEquivalence := h₁
  refine LocalizerMorphism.IsLocalizedEquivalence.of_equivalence fibrantToKan fun X Y p hp => ?_
  exact ⟨⟨X.obj, SSSet.fibrant_iff_kan.2 X.property⟩, ⟨Y.obj, SSSet.fibrant_iff_kan.2 Y.property⟩,
    ObjectProperty.homMk p.hom, SSSet.acyclic_of_trivFib hp, ⟨Iso.refl (Arrow.mk p)⟩⟩

/-! ## No Quillen equivalence -/

/-- **The inclusion is not a left Quillen equivalence**, for the orientals of the library. -/
theorem not_quillenEquivalence_orientals [(R orientals).IsRightAdjoint] :
    ¬ Conjecture641 orientals := by
  rintro ⟨h, hΦ⟩
  let Φ := ModelData.onFibrant (Adjunction.ofIsRightAdjoint (R orientals)) h
  have h₁ : fibrantOfLib.IsLocalizedEquivalence := isLocalizedEquivalence_fibrantOfLib
  have h₂ : fibrantToKan.IsLocalizedEquivalence := isLocalizedEquivalence_fibrantToKan
  have h₃ : Φ.IsLocalizedEquivalence := hΦ
  have h₄ : (fibrantOfLib.comp (Φ.comp fibrantToKan)).IsLocalizedEquivalence := inferInstance
  -- the composite is the nerve of the library between the fibrant objects
  let e : (fibrantOfLib.comp (Φ.comp fibrantToKan)).functor ≅
      Lib.Polygraph.nerveFibrant.functor :=
    NatIso.ofComponents (fun X => Lib.SSSet.Kan.isoMk (nerveIso.app X.obj))
      fun f => ObjectProperty.hom_ext _ (nerveIso.hom.naturality f.hom)
  have h₅ : (Lib.Polygraph.nerveFibrant.functor ⋙ Lib.SSSet.trivFib.Q).IsLocalization
      Lib.Polygraph.acyclicFib.{0} :=
    Functor.IsLocalization.of_iso _ (Functor.isoWhiskerRight e Lib.SSSet.trivFib.Q)
  exact Lib.Polygraph.not_isLocalizedEquivalence
    (LocalizerMorphism.IsLocalizedEquivalence.of_isLocalization_of_isLocalization
      Lib.Polygraph.nerveFibrant Lib.SSSet.trivFib.Q)

/-- **For the orientals of the library**: the inclusion of semi-simplicial sets into polygraphs
exists, it is the left adjoint in a Quillen pair, and it is not a left Quillen equivalence. -/
theorem quillenPair_not_quillenEquivalence : ∃ _ : (R orientals).IsRightAdjoint,
    ModelData.IsQuillenPair SSSet.modelData Polygraph.modelData.{0} (R orientals).leftAdjoint
      (R orientals) ∧ ¬ Conjecture641 orientals :=
  ⟨isRightAdjoint_R, @isQuillenPair_R isRightAdjoint_R,
    @not_quillenEquivalence_orientals isRightAdjoint_R⟩

end HenryConjecture641
