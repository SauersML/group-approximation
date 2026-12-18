/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.LiftingProperties.Adjunction
public import Mathlib.CategoryTheory.Localization.LocalizerMorphism
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Subfunctor.Image
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.Data.Fintype.Powerset

/-!
# The inclusion of semi-simplicial sets into positive polygraphs is not a left Quillen equivalence

This file states the theorem, with all its definitions; it uses nothing but Mathlib. The question is
the general Simpson conjecture for infinity-groupoids, as stated by S. Henry in 2018. The sources are

* [P] S. Henry, *Non-unital polygraphs form a presheaf category*, arXiv:1711.00744v2,
* [H] S. Henry, *Regular polygraphs and the Simpson conjecture*, arXiv:1807.02627v1,
* [W] S. Henry, *Weak model categories in classical and constructive mathematics*,
  arXiv:1807.02650v3,
* [S] R. Steiner, *Omega-categories and chain complexes*, arXiv:math/0403237.

[H], Conjecture 6.4.1: "The inclusion of [semi-simplicial sets] into P+ induced by Street's
orientals is a left Quillen equivalence, or equivalently, the inclusion of Preg → P+ is a left
Quillen equivalence." Here P+ is the category of positive polygraphs. Only the first form is
treated. The theorem at the end says that the inclusion of semi-simplicial sets is not a left Quillen
equivalence.

## Where this file differs from the print on purpose

Points 1 to 3 rest on results that are cited below and not proved here. The comparison in point 4 is
proved, in the file `Agree.lean`.

1. *Quillen equivalence* is condition (ii) of [W], Proposition 2.4.5, one of five that are proved
   equivalent there. The two classes of maps are defined, and the axioms of a weak model category
   are not mentioned.
2. *Fibrations of polygraphs* are defined by the maps in [H], Lemma 6.1.3, and not by plexes.
3. *The orientals* are Steiner's.
4. *Positive polygraphs* are defined inside the categories without identities. [H], 2.2.4, has
   polygraphs in categories with identities whose generators have ends of full dimension.

Henry proves that both sides are weak model categories ([H], Theorem 6.1.6; [W], Theorem 5.5.6, for
the structure of 5.2.1), that the homotopy category of a weak model category is equivalent to the
localization of its fibrant objects at the acyclic fibrations ([W], Theorem 2.2.6), and that a
Quillen pair is a Quillen equivalence if and only if its right adjoint induces an equivalence of
these localizations ([W], Proposition 2.4.5, (ii)). The maps that define fibrations in P+ below give
the same fibrations as Henry's ([H], Lemmas 6.1.2 and 6.1.3). The orientals are Steiner's; that they
are Street's is the remark in [H], 5.4.10. The inclusion is the functor that commutes with colimits
and takes the `n`-simplex to the `n`-th oriental ([H], 5.4.10 and 6.3.4), so it is the left adjoint
of the functor `R` below. With these cited results, the theorem says that the inclusion of
semi-simplicial sets into P+ belongs to a Quillen pair, but is not a left Quillen equivalence. Henry
shows that the inclusion into the regular polygraphs is a left Quillen functor ([H], 6.3.5).

The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. No human expert has reviewed
this work.

## Related work

The diagram behind the proof is Zhenyu Sun's: two crossing bars and the loop of interchange laws
around them. It is in *Counterexamples to homotopical pasting for positive polygraphs*, 15 December
2026, Zenodo 25218849, Theorem 1.2 and Section 4.4. Sun also computes there what strict pasting does
to the homotopy type of the diagram, after all arrows are inverted: the cofiber of the comparison
with the homotopy pushout is the sphere of dimension 6 (Theorem 1.2), the strict category has sixth
homology ℤ (Section 4.4), and its Euler characteristic is 0, where the homotopy pushout would have
-1 (Section 5). Sun uses the diagram, next to two other families of examples (Theorems 1.1 and
1.3), to answer another question: the strict category that is built freely on a positive polygraph
need not be freely built as a weak one. T. Campion (arXiv:2311.00200, abstract) calls the opposite,
for non-unital computads, Henry's conjecture.

Added here is that, because of this diagram, the inclusion in Conjecture 6.4.1 is not a left Quillen
equivalence, with a proof by a cup product.

Sun has published other texts on neighbouring questions in the same days: weak units in dimension
four (Zenodo 25134091), connected homotopy 3-types (Zenodo 25335608) and the failure of pasting for
regular 4-polygraphs (Zenodo 25337574).

Strict infinity-categories with identities give all homotopy types through the Street nerve, if one
inverts all functors whose nerve is a weak equivalence (A. Gagna, arXiv:1612.04450v2, Theorem 5.6;
an equivalence of homotopy categories). The statement here is about polygraphs, whose free
categories are taken without identities, and about other weak equivalences, those of Henry's weak
model structure.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `HenryConjecture641/Challenge.lean` and `HenryConjecture641/Defs.lean`)

set_option autoImplicit false

open CategoryTheory

namespace HenryConjecture641

universe u

/-! ## 1. Strict infinity-categories without identities -/

/-- A strict infinity-category, [P], Definition 1.1.1 (after Street), rule by rule. It has one sort:
an arrow is the same as its identities. `src k`, `tgt k` are the ends `π_k^-`, `π_k^+` in dimension
`k`, and `comp k x y` is `x #_k y`, first `x`, then `y`. -/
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

/-- `x` has dimension exactly `n`, [P], 1.1.2. -/
def InfCat.HasDim {X : Type u} (C : InfCat X) (n : ℕ) (x : X) : Prop :=
  C.src n x = x ∧ ∀ m, m < n → C.src m x ≠ x

/-- A strict infinity-category without identities, [P], A.5: the ends of an arrow have the full
dimension, and the dimension of a composite is the larger of the two. -/
structure NUCat where
  carrier : Type u
  str : InfCat carrier
  src_dim : ∀ n m x, str.HasDim m x → n < m → str.HasDim n (str.src n x)
  tgt_dim : ∀ n m x, str.HasDim m x → n < m → str.HasDim n (str.tgt n x)
  comp_dim : ∀ k n m x y h, str.HasDim n x → str.HasDim m y →
    str.HasDim (max n m) (str.comp k x y h)

namespace NUCat

/-- Strict functors that keep the dimension of every arrow, [P], A.5. -/
@[ext] structure Hom (C D : NUCat.{u}) where
  toFun : C.carrier → D.carrier
  map_src : ∀ n x, toFun (C.str.src n x) = D.str.src n (toFun x)
  map_tgt : ∀ n x, toFun (C.str.tgt n x) = D.str.tgt n (toFun x)
  map_comp : ∀ n x y h, ∃ h', toFun (C.str.comp n x y h) = D.str.comp n (toFun x) (toFun y) h'
  map_dim : ∀ n x, C.str.HasDim n x → D.str.HasDim n (toFun x)

/-- The identity functor. -/
def Hom.id (C : NUCat.{u}) : Hom C C :=
  ⟨fun x => x, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ h => ⟨h, rfl⟩, fun _ _ h => h⟩

/-- First `f`, then `g`. -/
def Hom.comp {C D E : NUCat.{u}} (f : Hom C D) (g : Hom D E) : Hom C E where
  toFun x := g.toFun (f.toFun x)
  map_src n x := (congrArg g.toFun (f.map_src n x)).trans (g.map_src n (f.toFun x))
  map_tgt n x := (congrArg g.toFun (f.map_tgt n x)).trans (g.map_tgt n (f.toFun x))
  map_comp n x y h :=
    let ⟨h₁, e₁⟩ := f.map_comp n x y h
    let ⟨h₂, e₂⟩ := g.map_comp n (f.toFun x) (f.toFun y) h₁
    ⟨h₂, (congrArg g.toFun e₁).trans e₂⟩
  map_dim n x h := g.map_dim n (f.toFun x) (f.map_dim n x h)

/-! ## 2. Polygraphs -/

/-- The arrows of dimension less than `n`. -/
def Below (C : NUCat.{u}) (n : ℕ) : Type u := {x : C.carrier // ∃ m, m < n ∧ C.str.HasDim m x}

/-- A functor to `D` that is defined on the arrows of `C` of dimension less than `n`. -/
@[ext] structure HomBelow (C D : NUCat.{u}) (n : ℕ) where
  toFun : C.Below n → D.carrier
  map_src : ∀ k x y, y.1 = C.str.src k x.1 → toFun y = D.str.src k (toFun x)
  map_tgt : ∀ k x y, y.1 = C.str.tgt k x.1 → toFun y = D.str.tgt k (toFun x)
  map_comp : ∀ k x y z h, z.1 = C.str.comp k x.1 y.1 h →
    ∃ h', toFun z = D.str.comp k (toFun x) (toFun y) h'
  map_dim : ∀ m x, C.str.HasDim m x.1 → D.str.HasDim m (toFun x)

/-- `y` is an `n`-dimensional arrow of `D` whose ends are the images of the ends of `x`. -/
def HomBelow.Fits {C D : NUCat.{u}} {n : ℕ} (F : HomBelow C D n) (x : C.carrier) (y : D.carrier) :
    Prop :=
  D.str.HasDim n y ∧ ∀ (k : ℕ) (z : C.Below n), k < n →
    (z.1 = C.str.src k x → D.str.src k y = F.toFun z) ∧
    (z.1 = C.str.tgt k x → D.str.tgt k y = F.toFun z)

/-- **`X` is the free category on a polygraph with the set `gen` of generators**, [H], 2.2.1: the
arrows of dimension at most `n` arise from those of dimension less than `n` by freely adding the
`n`-dimensional generators. So a functor `F` on the arrows below `n`, together with fitting values
`v` for the generators of dimension `n`, extends to exactly one functor on the arrows below `n + 1`.
This universal property is printed in [P], 1.2.1.

[H], 2.2.4, adds the generators to categories with identities and asks that their ends have the full
dimension ("positive"). Here this is done inside the categories without identities, where the ends
always have the full dimension. [P], A.5, says without proof that this is the same;
`positivePolygraphsAgree`, which is not part of the statement, proves it. -/
def IsPolygraph (X : NUCat.{u}) (gen : X.carrier → Prop) : Prop :=
  ∀ (n : ℕ) (E : NUCat.{u}) (F : HomBelow X E n)
    (v : ∀ x, gen x → X.str.HasDim n x → E.carrier), (∀ x hx hd, F.Fits x (v x hx hd)) →
    ∃! F' : HomBelow X E (n + 1),
      (∀ (x : X.Below n) (y : X.Below (n + 1)), y.1 = x.1 → F'.toFun y = F.toFun x) ∧
      ∀ (x : X.Below (n + 1)) hx hd, F'.toFun x = v x.1 hx hd

end NUCat

/-- A positive polygraph `X`, given by its free category `X.cat` and its generators. -/
structure Polygraph where
  cat : NUCat.{u}
  gen : cat.carrier → Prop
  isPolygraph : cat.IsPolygraph gen

namespace Polygraph

/-- The maps in P+ are the functors that take generators to generators, [H], 2.2.1. -/
@[ext] structure Hom (X Y : Polygraph.{u}) where
  functor : NUCat.Hom X.cat Y.cat
  map_gen : ∀ x, X.gen x → Y.gen (functor.toFun x)

/-- The category P+. -/
instance : Category.{u} Polygraph.{u} where
  Hom X Y := Polygraph.Hom X Y
  id X := ⟨NUCat.Hom.id X.cat, fun _ h => h⟩
  comp f g := ⟨f.functor.comp g.functor, fun x h => g.map_gen _ (f.map_gen x h)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

variable {L M : Polygraph.{u}}

/-- `Once i x w`: the arrow `w` of `M` is `x`, composed with arrows that come from `L` along `i`. So
`x` occurs in it exactly once, if `x` doesn't come from `L`. -/
inductive Once (i : L ⟶ M) (x : M.cat.carrier) : M.cat.carrier → Prop
  | self : Once i x x
  | left (k : ℕ) (w : M.cat.carrier) (a : L.cat.carrier)
      (h : M.cat.str.tgt k w = M.cat.str.src k (i.functor.toFun a)) :
      Once i x w → Once i x (M.cat.str.comp k w (i.functor.toFun a) h)
  | right (k : ℕ) (w : M.cat.carrier) (a : L.cat.carrier)
      (h : M.cat.str.tgt k (i.functor.toFun a) = M.cat.str.src k w) :
      Once i x w → Once i x (M.cat.str.comp k (i.functor.toFun a) w h)

/-- `M` arises from `L` by adding two generators, `x` of dimension `n` and `t` of dimension `n + 1`,
such that `x` occurs once in one end of `t` and not in the other. These are the maps of [H], Lemma
6.1.3, which says that they are pushouts of the generating anodyne maps of [H], 6.1.1; by Lemma
6.1.2 the generating ones are among them. So both define the same fibrations. Not proved here. -/
structure Anodyne (i : L ⟶ M) (n : ℕ) (x t : M.cat.carrier) : Prop where
  mono : Mono i
  gen_x : M.gen x
  gen_t : M.gen t
  dim_x : M.cat.str.HasDim n x
  dim_t : M.cat.str.HasDim (n + 1) t
  new_x : ∀ a, L.gen a → i.functor.toFun a ≠ x
  new_t : ∀ a, L.gen a → i.functor.toFun a ≠ t
  all_gen : ∀ y, M.gen y → y = x ∨ y = t ∨ ∃ a, L.gen a ∧ i.functor.toFun a = y
  once : (Once i x (M.cat.str.src n t) ∧ ∃ a, i.functor.toFun a = M.cat.str.tgt n t) ∨
    (Once i x (M.cat.str.tgt n t) ∧ ∃ a, i.functor.toFun a = M.cat.str.src n t)

end Polygraph

/-! ## 3. Fibrations and Quillen equivalences -/

/-- The two classes of maps that a weak model structure is generated from. All objects will be
cofibrant in the two examples below, so cofibrant objects are not mentioned. -/
structure ModelData (C : Type*) [Category* C] where
  /-- the cofibrations -/
  cof : MorphismProperty C
  /-- the generating anodyne maps -/
  anodyne : MorphismProperty C

namespace ModelData

variable {C D : Type*} [Category* C] [Category* D] (M : ModelData C) (N : ModelData D)

/-- An object is fibrant if maps to it extend along the anodyne maps, [H], 6.1.6; [W], 5.2.1. -/
def Fibrant : ObjectProperty C := fun X =>
  ∀ ⦃A B : C⦄ (i : A ⟶ B), M.anodyne i → ∀ f : A ⟶ X, ∃ g : B ⟶ X, i ≫ g = f

/-- The fibrations: the maps that have the right lifting property against the anodyne maps, [H],
6.1.6; [W], 5.2.1. As there, this is used only for maps between fibrant objects. -/
def Fibration : MorphismProperty C := M.anodyne.rlp

/-- The acyclic fibrations between fibrant objects, [W], Definition 2.1.7: fibrations that have the
right lifting property against all cofibrations. -/
def acyclicFib : MorphismProperty M.Fibrant.FullSubcategory := fun _ _ p =>
  M.Fibration p.hom ∧ M.cof.rlp p.hom

/-- An adjunction `F ⊣ G` is a Quillen pair, [W], Definition 2.4.1: `F` keeps cofibrations, and `G`
keeps fibrant objects and the fibrations between them. There `F` need only be defined on cofibrant
objects and `G` on fibrant ones. Here both are defined everywhere, and this restricts to a pair in
that sense. -/
structure IsQuillenPair (F : C ⥤ D) (G : D ⥤ C) : Prop where
  cof : ∀ ⦃A B : C⦄ (i : A ⟶ B), M.cof i → N.cof (F.map i)
  fibrant : ∀ X : D, N.Fibrant X → M.Fibrant (G.obj X)
  fib : ∀ ⦃X Y : D⦄ (p : X ⟶ Y), N.Fibrant X → N.Fibrant Y → N.Fibration p → M.Fibration (G.map p)

variable {M N}

/-- The right adjoint of a Quillen pair as a functor between the fibrant objects. It keeps acyclic
fibrations. -/
def onFibrant {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) (h : IsQuillenPair M N F G) :
    LocalizerMorphism N.acyclicFib M.acyclicFib where
  functor := M.Fibrant.lift (N.Fibrant.ι ⋙ G) fun X => h.fibrant X.obj X.property
  map X Y p hp := ⟨h.fib p.hom X.property Y.property hp.1, fun _ _ i hi =>
    (adj.hasLiftingProperty_iff i p.hom).1 (hp.2 (F.map i) (h.cof i hi))⟩

variable (M N)

/-- `F ⊣ G` is a Quillen equivalence: it is a Quillen pair, and `G` induces an equivalence between
the homotopy categories. This is condition (ii) of [W], Proposition 2.4.5, where it is proved to be
equivalent to four others. The homotopy category is taken to be the localization of the fibrant
objects at the acyclic fibrations; by [W], Theorem 2.2.6, this is so in every weak model category.
Neither is proved here. -/
def IsQuillenEquivalence {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) : Prop :=
  ∃ h : IsQuillenPair M N F G, (onFibrant adj h).IsLocalizedEquivalence

end ModelData

/-- The classes of maps in P+: the cofibrations are the monomorphisms, as in [H], 6.1.1 and 6.1.6,
and the generating anodyne maps are those of `Polygraph.Anodyne`. -/
def Polygraph.modelData : ModelData Polygraph.{u} where
  cof := MorphismProperty.monomorphisms Polygraph.{u}
  anodyne _ _ i := ∃ n x t, Anodyne i n x t

/-! ## 4. Semi-simplicial sets -/

/-- Semi-simplicial sets, [W], Definition 5.5.1: presheaves on the finite ordinals `[n]` with the
injective monotone maps. -/
abbrev SSSet := SemiSimplexCategoryᵒᵖ ⥤ Type

namespace SSSet

/-- The facet of the simplex `[n + 1]` that is opposite to the vertex `i`. -/
def facet {n : ℕ} (i : Fin (n + 2)) : SemiSimplexCategory.mk n ⟶ SemiSimplexCategory.mk (n + 1) :=
  SemiSimplexCategory.homEquiv.symm (Fin.succAboveOrderEmb i)

/-- The horn `Λ^k[n + 1]`: the union of the facets opposite to the vertices other than `k`. -/
def horn (n : ℕ) (k : Fin (n + 2)) : Subfunctor (yoneda.obj (SemiSimplexCategory.mk (n + 1))) :=
  ⨆ i : {i : Fin (n + 2) // i ≠ k}, Subfunctor.range (yoneda.map (facet i.1))

/-- The classes of maps for semi-simplicial sets, [W], Theorem 5.5.6 with 5.2.1: the cofibrations
are the monomorphisms, and the anodyne maps are the inclusions of the horns, in all dimensions
`≥ 1`. -/
def modelData : ModelData SSSet where
  cof := MorphismProperty.monomorphisms SSSet
  anodyne := MorphismProperty.ofHoms fun j : Σ n : ℕ, Fin (n + 2) => (horn j.1 j.2).ι

end SSSet

/-! ## 5. The orientals -/

/-- `x false s` and `x true s` say how often the face with the set `s` of vertices occurs in the
source half and in the target half of an arrow of the `n`-th oriental. -/
abbrev Table (n : ℕ) := Bool → Finset (Fin (n + 1)) → ℕ

/-- The coefficient of `a` in the boundary of the face `s` of the simplex: `(-1) ^ i`, if `a` is `s`
without its `i`-th vertex, counted from 0. -/
def incidence {n : ℕ} (s a : Finset (Fin (n + 1))) : ℤ :=
  ∑ v ∈ s with s.erase v = a, (-1) ^ (s.filter (· < v)).card

/-- The tables that are arrows, [S], Definitions 2.6 and 2.8, for the chain complex of the
`n`-simplex: in dimension 0 both halves have the sum 1, and the boundary of each half in dimension
`d + 1` is the target half minus the source half in dimension `d`. -/
structure IsCell {n : ℕ} (x : Table n) : Prop where
  empty : ∀ e, x e ∅ = 0
  aug : ∀ e, ∑ v, x e {v} = 1
  boundary : ∀ e a, a.Nonempty → ∑ s, (x e s : ℤ) * incidence s a = x true a - x false a

/-- The source (`e = false`) or the target (`e = true`) in dimension `k`, [S], Definition 2.6: `x`
in the dimensions below `k`, the chosen half of `x` in dimension `k`, and nothing above. A face of
dimension `k` has `k + 1` vertices. -/
def cut {n : ℕ} (e : Bool) (k : ℕ) (x : Table n) : Table n := fun e' s =>
  if s.card ≤ k then x e' s else if s.card = k + 1 then x e s else 0

/-- The atom of a face `s`, [S], Definition 3.2, computed in Example 3.8: a non-empty subset `a` of
`s` lies in the target half if each vertex of `s` outside `a` has an even number of vertices of `a`
before it, and in the source half if each has an odd number. -/
def atom {n : ℕ} (s : Finset (Fin (n + 1))) : Table n := fun e a =>
  if a.Nonempty ∧ a ⊆ s ∧ ∀ v ∈ s \ a, (Even (a.filter (· < v)).card ↔ e = true) then 1 else 0

/-- **`O` is the functor of the orientals**, `[n] ↦ O_n`, as a functor to P+. By `c`, the arrows of
`O_n` are the tables that satisfy `IsCell`, and source, target and composite are given by Steiner's
formulas, [S], Definition 2.6; `comp` says `x #_k y = x + y - (target of x in dimension k)`. The
generators are the atoms of the non-empty faces, and a face map takes the atom of a face to the atom
of its image.

This determines `O` up to a unique isomorphism. That Steiner's orientals are Street's is the remark
in [H], 5.4.10, and [S], Example 3.8. Not proved here. -/
structure IsOrientals (O : SemiSimplexCategory ⥤ Polygraph.{0})
    (c : ∀ n : SemiSimplexCategory, (O.obj n).cat.carrier → Table n.len) : Prop where
  injective : ∀ n, Function.Injective (c n)
  isCell_iff : ∀ n x, IsCell x ↔ ∃ a, c n a = x
  src : ∀ n k a, c n ((O.obj n).cat.str.src k a) = cut false k (c n a)
  tgt : ∀ n k a, c n ((O.obj n).cat.str.tgt k a) = cut true k (c n a)
  comp : ∀ n k a b h e s,
    c n ((O.obj n).cat.str.comp k a b h) e s + cut true k (c n a) e s = c n a e s + c n b e s
  gen_iff : ∀ n a, (O.obj n).gen a ↔ ∃ s, s.Nonempty ∧ c n a = atom s
  face : ∀ (m n : SemiSimplexCategory) (f : m ⟶ n) (a : (O.obj m).cat.carrier)
    (s : Finset (Fin (m.len + 1))), s.Nonempty → c m a = atom s →
      c n ((O.map f).functor.toFun a) = atom (s.map (SemiSimplexCategory.homEquiv f).toEmbedding)

/-! ## 6. The conjecture -/

/-- The functor `R` from P+ to semi-simplicial sets: `R(X)_n = Hom(O_n, X)`. In [H], 6.3.1, the
letter R stands for another functor, the geometric realization. -/
def R (O : SemiSimplexCategory ⥤ Polygraph.{0}) : Polygraph.{0} ⥤ SSSet :=
  yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj O.op

/-- **[H], Conjecture 6.4.1, first form**, for the functor `O` of the orientals: the inclusion of
semi-simplicial sets into P+ is a left Quillen equivalence. The inclusion is the left adjoint of
`R`, because it commutes with colimits and takes the `n`-simplex to `O_n` ([H], 5.4.10 and 6.3.4).
All sets are in `Type`: those of a semi-simplicial set, those of a polygraph, and also those of the
categories `E` in `IsPolygraph`. -/
def Conjecture641 (O : SemiSimplexCategory ⥤ Polygraph.{0}) [(R O).IsRightAdjoint] : Prop :=
  ModelData.IsQuillenEquivalence SSSet.modelData Polygraph.modelData.{0}
    (Adjunction.ofIsRightAdjoint (R O))

-- END SHARED BLOCK

/-- **The inclusion of semi-simplicial sets into P+ is not a left Quillen equivalence.** S. Henry,
arXiv:1807.02627v1, Conjecture 6.4.1, first form, asks for one. In full: the orientals exist in P+;
and for the orientals, in whatever way they are given, the inclusion of semi-simplicial sets exists,
it is the left adjoint in a Quillen pair, and it is not a left Quillen equivalence. -/
theorem inclusion_not_quillenEquivalence :
    (∃ O c, IsOrientals O c) ∧
      ∀ O c, IsOrientals O c → ∃ _ : (R O).IsRightAdjoint,
        ModelData.IsQuillenPair SSSet.modelData Polygraph.modelData (R O).leftAdjoint (R O) ∧
          ¬ Conjecture641 O := by
  sorry

end HenryConjecture641
