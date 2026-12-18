/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.CatMathlib
public import HenryConjecture641.StrictCat.Poly.PolyOf
public import Mathlib.CategoryTheory.LiftingProperties.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Composition

/-!
# The category of polygraphs without identities, and its classes of maps

* `Polygraph`: a category without identities that is free on a set of generators; the maps take
  generators to generators (S. Henry, arXiv:1807.02627, 2.2.4 and 2.2.1).
* `Polygraph.Cofibration`: maps that are injective on generators. S. Henry, arXiv:1807.02627, 6.1.1,
  has the monomorphisms. These are the same maps, `Polygraph.mono_iff` in `Mono.lean`; for
  polygraphs with identities this is printed in arXiv:1711.00744v2, 1.2.5.
* `Polygraph.Anodyne`: a map that adds a generator `x` of dimension `n` and a generator `t` of
  dimension `n + 1`, such that `x` occurs once in one end of `t` and not in the other. By 6.1.3 in
  arXiv:1807.02627 these are the pushouts of the generating anodyne maps of 6.1.1, and by 6.1.2
  those are among them. So both give the same fibrations. This is not proved here. Only one such
  step is meant; in print, "anodyne" also includes transfinite composites and retracts.
* `Polygraph.Fibration`, `Polygraph.Fibrant`: lifting against the anodyne maps (6.1.1). In print,
  this describes the fibrations between fibrant objects, and only those are used in the end.
* `Polygraph.AcyclicFib`: fibrations that lift against all cofibrations (S. Henry,
  arXiv:1807.02650, 2.1.7, where the cofibrations are between cofibrant objects; here every object
  is cofibrant, arXiv:1807.02627, 6.1.6).
* `Polygraph.ofCat C`: the polygraph with one generator for each pair of parallel arrows and each
  arrow of `C` between their images (arXiv:1807.02627, 6.2), and the functor `Polygraph.out C` from
  its free category to `C`.
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory

namespace HenryConjecture641.Lib

universe u

/-- A polygraph without identities: a category that is free on a set of generators. -/
structure Polygraph where
  cat : NUCat.{u}
  gen : cat.carrier → Prop
  isPoly : NUCat.IsPolygraph cat gen

namespace Polygraph

/-! ## The category -/

/-- A map of polygraphs: a functor that takes generators to generators. -/
@[ext] structure Hom (X Y : Polygraph.{u}) where
  functor : X.cat ⟶ Y.cat
  map_gen : ∀ x, X.gen x → Y.gen (functor.toFun x)

instance : Category.{u} Polygraph.{u} where
  Hom X Y := Polygraph.Hom X Y
  id X := ⟨𝟙 X.cat, fun _ h => h⟩
  comp f g := ⟨f.functor ≫ g.functor, fun _ h => g.map_gen _ (f.map_gen _ h)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

variable {L M X Y Z : Polygraph.{u}}

theorem hom_ext {f g : X ⟶ Y} (h : f.functor = g.functor) : f = g := Polygraph.Hom.ext h

theorem comp_functor (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).functor = f.functor ≫ g.functor := rfl

theorem id_functor (X : Polygraph.{u}) : (𝟙 X : X ⟶ X).functor = 𝟙 X.cat := rfl

/-- The free category on a polygraph. -/
def toCat : Polygraph.{u} ⥤ NUCat.{u} where
  obj X := X.cat
  map f := f.functor
  map_id _ := rfl
  map_comp _ _ := rfl

/-! ## The classes of maps -/

/-- A map that is injective on generators. -/
def Cofibration (i : L ⟶ M) : Prop :=
  ∀ x y, L.gen x → L.gen y → i.functor.toFun x = i.functor.toFun y → x = y

/-- One anodyne step: `M` is `L` with two more generators, `x` of dimension `n` and `t` of dimension
`n + 1`. In one end of `t` the generator `x` occurs once, and the other end comes from `L`. -/
structure Anodyne (i : L ⟶ M) (n : Nat) (x t : M.cat.carrier) : Prop where
  cof : Cofibration i
  gen_x : M.gen x
  gen_t : M.gen t
  dim_x : M.cat.dim x = n
  dim_t : M.cat.dim t = n + 1
  new_x : ∀ a, L.gen a → i.functor.toFun a ≠ x
  new_t : ∀ a, L.gen a → i.functor.toFun a ≠ t
  gens : ∀ y, M.gen y → y = x ∨ y = t ∨ ∃ a, L.gen a ∧ i.functor.toFun a = y
  once : (NUCat.Once i.functor x (M.cat.str.src n t) ∧
            ∃ a, i.functor.toFun a = M.cat.str.tgt n t) ∨
         (NUCat.Once i.functor x (M.cat.str.tgt n t) ∧
            ∃ a, i.functor.toFun a = M.cat.str.src n t)

/-- Lifting against the anodyne maps. For maps between fibrant polygraphs this is a fibration. -/
def Fibration (p : X ⟶ Y) : Prop :=
  ∀ (L M : Polygraph.{u}) (i : L ⟶ M) (n : Nat) (x t : M.cat.carrier), Anodyne i n x t →
    HasLiftingProperty i p

/-- Maps to `X` extend along the anodyne maps. -/
def Fibrant (X : Polygraph.{u}) : Prop :=
  ∀ (L M : Polygraph.{u}) (i : L ⟶ M) (n : Nat) (x t : M.cat.carrier), Anodyne i n x t →
    ∀ f : L ⟶ X, ∃ g : M ⟶ X, i ≫ g = f

/-- A fibration that lifts against all cofibrations. -/
def AcyclicFib (p : X ⟶ Y) : Prop :=
  Fibration p ∧ ∀ (L M : Polygraph.{u}) (i : L ⟶ M), Cofibration i → HasLiftingProperty i p

/-- The second condition is enough, because anodyne maps are cofibrations. -/
theorem acyclicFib_iff {p : X ⟶ Y} : AcyclicFib p ↔
    ∀ (L M : Polygraph.{u}) (i : L ⟶ M), Cofibration i → HasLiftingProperty i p :=
  ⟨fun h => h.2, fun h => ⟨fun L M i _ _ _ hi => h L M i hi.cof, h⟩⟩

/-- The lift in a square with a cofibration and an acyclic fibration. -/
theorem AcyclicFib.exists_lift {p : X ⟶ Y} (hp : AcyclicFib p) {i : L ⟶ M} (hi : Cofibration i)
    {f : L ⟶ X} {g : M ⟶ Y} (h : f ≫ p = i ≫ g) : ∃ k : M ⟶ X, i ≫ k = f ∧ k ≫ p = g := by
  have := hp.2 L M i hi
  have sq : CommSq f i p g := ⟨h⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

/-- A map with such lifts is an acyclic fibration. -/
theorem AcyclicFib.of_lift {p : X ⟶ Y}
    (h : ∀ (L M : Polygraph.{u}) (i : L ⟶ M), Cofibration i → ∀ (f : L ⟶ X) (g : M ⟶ Y),
      f ≫ p = i ≫ g → ∃ k : M ⟶ X, i ≫ k = f ∧ k ≫ p = g) : AcyclicFib p :=
  acyclicFib_iff.2 fun L M i hi => ⟨fun {f g} sq => by
    obtain ⟨k, h₁, h₂⟩ := h L M i hi f g sq.w
    exact ⟨⟨⟨k, h₁, h₂⟩⟩⟩⟩

theorem AcyclicFib.id (X : Polygraph.{u}) : AcyclicFib (𝟙 X) :=
  acyclicFib_iff.2 fun _ _ _ _ => inferInstance

theorem AcyclicFib.comp {p : X ⟶ Y} {q : Y ⟶ Z} (hp : AcyclicFib p) (hq : AcyclicFib q) :
    AcyclicFib (p ≫ q) :=
  acyclicFib_iff.2 fun L M i hi => by
    have := hp.2 L M i hi
    have := hq.2 L M i hi
    infer_instance

/-- What lies over a fibrant polygraph by an acyclic fibration is fibrant. -/
theorem AcyclicFib.fibrant {p : X ⟶ Y} (hp : AcyclicFib p) (hY : Fibrant Y) : Fibrant X := by
  intro L M i n x t h f
  obtain ⟨g, hg⟩ := hY L M i n x t h (f ≫ p)
  obtain ⟨k, hk, -⟩ := hp.exists_lift h.cof hg.symm
  exact ⟨k, hk⟩

/-- Fibrant polygraphs, as a property of objects. -/
def fibrant : ObjectProperty Polygraph.{u} := fun X => Fibrant X

/-- Acyclic fibrations between fibrant polygraphs. -/
def acyclicFib : MorphismProperty fibrant.{u}.FullSubcategory := fun _ _ p => AcyclicFib p.hom

instance : acyclicFib.{u}.IsMultiplicative where
  id_mem X := AcyclicFib.id X.obj
  comp_mem _ _ hf hg := AcyclicFib.comp hf hg

/-! ## The polygraph of a category -/

/-- The polygraph with one generator for each sphere and each arrow of `C` over its ends. -/
noncomputable def ofCat (C : NUCat.{u}) : Polygraph.{u} :=
  ⟨NUCat.polyOf C, NUCat.polyGen C, NUCat.polyOf_isPolygraph C⟩

/-- The functor from the free category on `ofCat C` to `C`. -/
noncomputable def out (C : NUCat.{u}) : (ofCat C).cat ⟶ C := NUCat.polyTo C

theorem out_trivFib (C : NUCat.{u}) : NUCat.TrivFib (out C) :=
  NUCat.polyTo_trivFib C

end Polygraph

end HenryConjecture641.Lib
