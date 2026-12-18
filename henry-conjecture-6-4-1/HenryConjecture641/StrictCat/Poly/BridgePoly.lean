/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.Poly.Mono
public import HenryConjecture641.StrictCat.Poly.OrientalsExist
public import HenryConjecture641.StrictCat.Poly.PolyCat
public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.CategoryTheory.LiftingProperties.Adjunction

/-!
# The definitions in the statement of the conjecture are those of the library: polygraphs

* `Polygraph.libEquiv`: the category of polygraphs in `Defs.lean` and the one of the library
  are equivalent. The functors in both directions are the identity on arrows and generators.
* `Polygraph.mono_iff_cofibration`: the monomorphisms in the statement are the cofibrations of the
  library, that is, the maps that are injective on generators. This is `Lib.Polygraph.mono_iff`,
  carried over by the equivalence.
* `Polygraph.anodyne_toLib_iff`: the anodyne maps are the same.
* `Polygraph.fibrant_toLib_iff`: so are the fibrant polygraphs.
* `Polygraph.fibration_toLib`, `Polygraph.acyclicFib_toLib`, `Polygraph.acyclicFib_ofLib`:
  fibrations and acyclic fibrations pass over.

The lifting properties pass over by the adjunctions that belong to the equivalence.
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory

namespace HenryConjecture641

universe u

namespace Polygraph

/-! ## The equivalence -/

/-- A polygraph in the sense of the statement as a polygraph of the library. -/
def toLibObj (X : Polygraph.{u}) : Lib.Polygraph.{u} where
  cat := X.cat.toLib
  gen := X.gen
  isPoly := NUCat.isPolygraph_toLib_iff.2 X.isPolygraph

/-- The same for maps. -/
def toLibMap {X Y : Polygraph.{u}} (f : X ⟶ Y) :
    Lib.Polygraph.Hom (toLibObj X) (toLibObj Y) where
  functor := NUCat.Hom.toLib f.functor
  map_gen := f.map_gen

/-- Polygraphs in the sense of the statement as polygraphs of the library. -/
def toLib : Polygraph.{u} ⥤ Lib.Polygraph.{u} where
  obj := toLibObj
  map f := toLibMap f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **The two categories of polygraphs are equivalent.** -/
def libEquiv : Lib.Polygraph.{u} ≌ Polygraph.{u} :=
  CategoryTheory.Equivalence.mk ofLib toLib
    (NatIso.ofComponents (fun X => (Iso.refl X : X ≅ (ofLib ⋙ toLib).obj X)) fun _ => rfl)
    (NatIso.ofComponents (fun X => (Iso.refl X : (toLib ⋙ ofLib).obj X ≅ X)) fun _ => rfl)

/-- Lifting properties against maps of the library. -/
theorem hasLiftingProperty_toLib_iff {L M : Lib.Polygraph.{u}} (i : L ⟶ M)
    {X Y : Polygraph.{u}} (p : X ⟶ Y) :
    HasLiftingProperty (ofLib.map i) p ↔ HasLiftingProperty i (toLib.map p) :=
  libEquiv.toAdjunction.hasLiftingProperty_iff i p

/-- Lifting properties of maps of the library. -/
theorem hasLiftingProperty_ofLib_iff {L M : Polygraph.{u}} (i : L ⟶ M)
    {X Y : Lib.Polygraph.{u}} (p : X ⟶ Y) :
    HasLiftingProperty (toLib.map i) p ↔ HasLiftingProperty i (ofLib.map p) :=
  libEquiv.symm.toAdjunction.hasLiftingProperty_iff i p

/-! ## Cofibrations -/

/-- **The monomorphisms are the cofibrations of the library**, the maps that are injective on
generators. -/
theorem mono_iff_cofibration {L M : Polygraph.{u}} (i : L ⟶ M) :
    Mono i ↔ Lib.Polygraph.Cofibration (toLib.map i) := by
  have h : toLib.{u}.IsEquivalence := libEquiv.{u}.isEquivalence_inverse
  exact (toLib.mono_map_iff_mono i).symm.trans Lib.Polygraph.mono_iff

/-! ## Anodyne maps -/

section Anodyne

variable {L M : Polygraph.{u}} {i : L ⟶ M} {x w : M.cat.carrier}

theorem once_of_lib (h : Lib.NUCat.Once (toLib.map i).functor x w) : Once i x w :=
  Lib.NUCat.Once.rec (motive := fun w _ => Once i x w) Once.self
    (fun k w a h _ ih => Once.left k w a h ih) (fun k w a h _ ih => Once.right k w a h ih) h

theorem once_toLib (h : Once i x w) : Lib.NUCat.Once (toLib.map i).functor x w :=
  Once.rec (motive := fun w _ => Lib.NUCat.Once (toLib.map i).functor x w)
    Lib.NUCat.Once.self
    (fun k w a h _ ih => by
      have e := Lib.NUCat.Once.left (i := (toLib.map i).functor) (x := x) k w a h ih
      exact e)
    (fun k w a h _ ih => by
      have e := Lib.NUCat.Once.right (i := (toLib.map i).functor) (x := x) k w a h ih
      exact e) h

variable (i) in
/-- **The anodyne maps are the same.** -/
theorem anodyne_toLib_iff (n : ℕ) (x t : M.cat.carrier) :
    Lib.Polygraph.Anodyne (toLib.map i) n x t ↔ Anodyne i n x t where
  mp h :=
    { mono := (mono_iff_cofibration i).2 h.cof
      gen_x := h.gen_x
      gen_t := h.gen_t
      dim_x := (NUCat.dim_toLib_eq_iff (C := M.cat)).1 h.dim_x
      dim_t := (NUCat.dim_toLib_eq_iff (C := M.cat)).1 h.dim_t
      new_x := h.new_x
      new_t := h.new_t
      all_gen := h.gens
      once := h.once.imp (fun h => ⟨once_of_lib h.1, h.2⟩) fun h => ⟨once_of_lib h.1, h.2⟩ }
  mpr h :=
    { cof := (mono_iff_cofibration i).1 h.mono
      gen_x := h.gen_x
      gen_t := h.gen_t
      dim_x := (NUCat.dim_toLib_eq_iff (C := M.cat)).2 h.dim_x
      dim_t := (NUCat.dim_toLib_eq_iff (C := M.cat)).2 h.dim_t
      new_x := h.new_x
      new_t := h.new_t
      gens := h.all_gen
      once := h.once.imp (fun h => ⟨once_toLib h.1, h.2⟩) fun h => ⟨once_toLib h.1, h.2⟩ }

end Anodyne

/-! ## Fibrant polygraphs, fibrations, acyclic fibrations -/

/-- **The fibrant polygraphs are the same.** -/
theorem fibrant_toLib_iff (X : Polygraph.{u}) :
    Lib.Polygraph.Fibrant (toLib.obj X) ↔ modelData.Fibrant X := by
  constructor
  · rintro h L M i ⟨n, x, t, hi⟩ f
    obtain ⟨g, hg⟩ := h (toLib.obj L) (toLib.obj M) (toLib.map i) n x t
      ((anodyne_toLib_iff i n x t).2 hi) (toLib.map f)
    exact ⟨ofLib.map g, congrArg (fun q : toLib.obj L ⟶ toLib.obj X => ofLib.map q) hg⟩
  · intro h L M i n x t hi f
    let f' : ofLib.obj L ⟶ X := ofLib.map f
    obtain ⟨g, hg⟩ := h (ofLib.map i)
      ⟨n, x, t, (anodyne_toLib_iff (ofLib.map i) n x t).1 hi⟩ f'
    exact ⟨toLib.map g, congrArg (fun q : ofLib.obj L ⟶ X => toLib.map q) hg⟩

/-- A fibrant polygraph of the library is fibrant in the sense of the statement. -/
theorem fibrant_ofLib {X : Lib.Polygraph.{u}} (h : Lib.Polygraph.Fibrant X) :
    modelData.Fibrant (ofLib.obj X) :=
  (fibrant_toLib_iff (ofLib.obj X)).1 h

/-- Fibrations in the sense of the statement are fibrations in the library. -/
theorem fibration_toLib {X Y : Polygraph.{u}} {p : X ⟶ Y} (hp : modelData.Fibration p) :
    Lib.Polygraph.Fibration (toLib.map p) := fun _ _ i n x t hi =>
  (hasLiftingProperty_toLib_iff i p).1
    (hp (ofLib.map i) ⟨n, x, t, (anodyne_toLib_iff (ofLib.map i) n x t).1 hi⟩)

/-- Maps with the right lifting property against the monomorphisms are acyclic fibrations in the
library. -/
theorem acyclicFib_toLib {X Y : Polygraph.{u}} {p : X ⟶ Y} (hp : modelData.cof.rlp p) :
    Lib.Polygraph.AcyclicFib (toLib.map p) :=
  Lib.Polygraph.acyclicFib_iff.2 fun _ _ i hi =>
    (hasLiftingProperty_toLib_iff i p).1
      (hp (ofLib.map i) ((mono_iff_cofibration (ofLib.map i)).2 hi))

/-- Acyclic fibrations of the library are acyclic fibrations in the sense of the statement. -/
theorem acyclicFib_ofLib {X Y : Lib.Polygraph.{u}} {p : X ⟶ Y}
    (hp : Lib.Polygraph.AcyclicFib p) :
    modelData.Fibration (ofLib.map p) ∧ modelData.cof.rlp (ofLib.map p) := by
  have h : ∀ ⦃L M : Polygraph.{u}⦄ (i : L ⟶ M), Mono i →
      HasLiftingProperty i (ofLib.map p) := fun L M i hi =>
    (hasLiftingProperty_ofLib_iff i p).1
      (hp.2 (toLib.obj L) (toLib.obj M) (toLib.map i) ((mono_iff_cofibration i).1 hi))
  refine ⟨?_, fun _ _ i hi => h i hi⟩
  rintro L M i ⟨n, x, t, hi⟩
  exact h i hi.mono

end Polygraph

end HenryConjecture641
