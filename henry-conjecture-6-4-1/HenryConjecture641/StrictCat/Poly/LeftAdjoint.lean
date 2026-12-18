/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.SemiSimplicial.Lifting
public import HenryConjecture641.StrictCat.EM
public import HenryConjecture641.StrictCat.Faces
public import HenryConjecture641.StrictCat.Nerve
public import HenryConjecture641.StrictCat.Poly.Generated
public import HenryConjecture641.StrictCat.Poly.PolyNerve
public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# The left adjoint of the nerve of polygraphs

The nerve of polygraphs has a left adjoint (`Polygraph.realizeAdj`), and every left adjoint takes
monomorphisms to maps that are injective on generators (`Polygraph.cofibration_map_of_mono`). This
is the functor from semi-simplicial sets to polygraphs in the general Simpson conjecture of
S. Henry, arXiv:1807.02627, 6.4.1. Here it is constructed directly.

*The category.* A test category for `X` is a category `D` with a map from `X` to its nerve. A
simplex `x` of dimension `k` and an arrow `a` of the oriental `O_k` give one arrow in each test
category. `SSSet.freeCat X` is the category that these families generate. Functors from it to `D`
are the same as maps from `X` to the nerve of `D` (`SSSet.desc`, `SSSet.unitAt_desc`,
`SSSet.freeCat_hom_ext`).

*It is a polygraph* (`SSSet.isPolygraph_freeCat`), with the images of the generators of the
orientals as generators. Let `F` be a functor to `E` on the arrows below `n`, with values for the
generators of dimension `n`. For each simplex `x` of `X`, of dimension `k`, pull both back to `O_k`.
This is a polygraph, so there is exactly one extension. Because there is only one, the extensions
for the simplices are compatible with faces. Together they are a map from `X` to the nerve of
`Ch E (n + 1)` (`SSSet.exists_map_ch`), and so a functor on the arrows below `n + 1`.

*Different simplices give different generators* (`SSSet.cell_injective`). In the same way, the
values 1 at the simplex `x` and 0 at all others of its dimension `n` give a map from `X` to the
nerve of `Ch (EM ℤ n) (n + 1)`, and this separates `x` from the others.
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory Opposite

namespace HenryConjecture641.Lib

universe u

/-! ## Values for generators, pulled back along a functor -/

namespace NUCat

variable {C D E : NUCat.{u}} {n : ℕ} {genC : C.carrier → Prop} {genD : D.carrier → Prop}

/-- Values for the generators of `D` give values for those of `C`. -/
def GenValues.pull (f : Hom C D) (hf : ∀ a, genC a → genD (f.toFun a)) {F : Hom (D.below n) E}
    (φ : GenValues D genD F) : GenValues C genC ((f.below n).comp F) where
  val a ha hd := φ.val (f.toFun a) (hf a ha) ((f.dim_map a).trans hd)
  dim_val a ha hd := φ.dim_val (f.toFun a) (hf a ha) ((f.dim_map a).trans hd)
  bd_val a ha hd e j hj :=
    (φ.bd_val (f.toFun a) (hf a ha) ((f.dim_map a).trans hd) e j hj).trans
      (congrArg F.toFun (Subtype.ext (f.map_bd e j a).symm))

theorem Extends.pull (f : Hom C D) (hf : ∀ a, genC a → genD (f.toFun a)) {F : Hom (D.below n) E}
    {φ : GenValues D genD F} {G : Hom (D.below (n + 1)) E} (h : Extends F φ G) :
    Extends ((f.below n).comp F) (φ.pull f hf) ((f.below (n + 1)).comp G) where
  old a ha := h.old (f.toFun a) (Nat.lt_of_le_of_lt (Nat.le_of_eq (f.dim_map a)) ha)
  gens a ha hd := h.gens (f.toFun a) (hf a ha) ((f.dim_map a).trans hd)

end NUCat

/-! ## Arrows of `EM A n` below dimension `n` -/

namespace EM

variable {A : Type u} [AddCommGroup A] {n : ℕ}

theorem cat_dim_mk (m : ℕ) (v : A) (h : m < n → v = 0) : (EM A n).dim (mk m v h) = m :=
  NUCat.dim_eq_iff.2 (hasDim_iff.2 (dim_mk m v h))

/-- Below `n` there is one arrow in each dimension. -/
theorem eq_of_dim_lt {x y : (EM A n).carrier} (h : (EM A n).dim x = (EM A n).dim y)
    (hx : (EM A n).dim x < n) : x = y := by
  have h₁ : dim x = (EM A n).dim x := hasDim_iff.1 ((EM A n).hasDim_dim x)
  have h₂ : dim y = (EM A n).dim y := hasDim_iff.1 ((EM A n).hasDim_dim y)
  have h₃ : dim x < n := by omega
  have h₄ : dim y < n := by omega
  exact ext (h₁.trans (h.trans h₂.symm)) ((val_eq_zero h₃).trans (val_eq_zero h₄).symm)

/-- The arrow of the same dimension as `x`. -/
noncomputable def low {C : NUCat.{u}} (x : (C.below n).carrier) : (EM A n).carrier :=
  mk ((C.below n).dim x) 0 fun _ => rfl

theorem dim_low {C : NUCat.{u}} (x : (C.below n).carrier) :
    (EM A n).dim (low x) = (C.below n).dim x := cat_dim_mk ((C.below n).dim x) 0 fun _ => rfl

theorem low_lt {C : NUCat.{u}} (x : (C.below n).carrier) :
    (EM A n).dim (low x) < n :=
  Nat.lt_of_le_of_lt (Nat.le_of_eq ((dim_low x).trans (C.below_dim x))) x.2

variable (A n) in
/-- The only functor to `EM A n` on the arrows below `n`. -/
noncomputable def ofBelow (C : NUCat.{u}) : NUCat.Hom (C.below n) (EM A n) :=
  NUCat.Hom.ofBd low
    (fun e k x => eq_of_dim_lt ((dim_low _).trans (((C.below n).dim_bd e k x).trans
      ((congrArg (min k) (dim_low x)).symm.trans ((EM A n).dim_bd e k (low x)).symm))) (low_lt _))
    (fun k x y h h' => eq_of_dim_lt ((dim_low _).trans (((C.below n).dim_comp k x y h).trans
      ((congrArg₂ max (dim_low x) (dim_low y)).symm.trans
        ((EM A n).dim_comp k (low x) (low y) h').symm))) (low_lt _))
    dim_low

end EM

namespace SSSet

/-! ## Faces of orientals -/

/-- The functor of a face map. -/
abbrev faceHom {k l : SemiSimplexCategory} (β : l ⟶ k) : oriental l.len ⟶ oriental k.len :=
  orientalMap (SemiSimplexCategory.homEquiv β)

theorem faceHom_id {k : SemiSimplexCategory} (a : (oriental k.len).carrier) :
    (faceHom (𝟙 k)).toFun a = a :=
  congrArg (fun f : oriental k.len ⟶ oriental k.len => NUCat.Hom.toFun f a) (orientals.map_id k)

theorem faceHom_comp {k l m : SemiSimplexCategory} (α : m ⟶ l) (β : l ⟶ k)
    (a : (oriental m.len).carrier) :
    (faceHom (α ≫ β)).toFun a = (faceHom β).toFun ((faceHom α).toFun a) :=
  congrArg (fun f : oriental m.len ⟶ oriental k.len => NUCat.Hom.toFun f a)
    (orientals.map_comp α β)

/-- The generators of the oriental. -/
abbrev IsCell (n : ℕ) : (oriental n).carrier → Prop := DirCx.IsGen (DirCx.simplex_good n)

theorem isPolygraph_oriental (n : ℕ) : NUCat.IsPolygraph (oriental n) (IsCell n) :=
  DirCx.isPolygraph_nu (DirCx.simplex_good n)

theorem faceHom_atom {k l : SemiSimplexCategory} (β : l ⟶ k) (s : (DirCx.simplex l.len).B) :
    (faceHom β).toFun (DirCx.atom (DirCx.simplex_good l.len) s) =
      DirCx.atom (DirCx.simplex_good k.len) ((incl β).toFun s) :=
  (incl β).functor_atom (DirCx.simplex_good l.len) (DirCx.simplex_good k.len) s

theorem isCell_faceHom {k l : SemiSimplexCategory} (β : l ⟶ k) {a : (oriental l.len).carrier}
    (ha : IsCell l.len a) : IsCell k.len ((faceHom β).toFun a) := by
  obtain ⟨s, rfl⟩ := ha
  exact ⟨(incl β).toFun s, (faceHom_atom β s).symm⟩

/-- The top cell of the oriental. -/
def topCell (k : SemiSimplexCategory) : (oriental k.len).carrier :=
  DirCx.atom (DirCx.simplex_good k.len) (DirCx.whole k.len)

theorem isCell_topCell (k : SemiSimplexCategory) : IsCell k.len (topCell k) :=
  ⟨DirCx.whole k.len, rfl⟩

theorem dim_topCell (k : SemiSimplexCategory) : (oriental k.len).dim (topCell k) = k.len :=
  (DirCx.dim_atom (DirCx.simplex_good k.len) (DirCx.whole k.len)).trans (DirCx.whole_dim k.len)

/-- A face map is determined by its value at the top cell. -/
theorem eq_of_faceHom_topCell {k l : SemiSimplexCategory} {α β : l ⟶ k}
    (h : (faceHom α).toFun (topCell l) = (faceHom β).toFun (topCell l)) : α = β :=
  hom_eq_of_incl_whole (DirCx.atom_injective (DirCx.simplex_good k.len)
    ((faceHom_atom α (DirCx.whole l.len)).symm.trans
      (h.trans (faceHom_atom β (DirCx.whole l.len)))))

/-- Each generator is the top cell of a face. -/
theorem exists_faceHom_topCell {k l : SemiSimplexCategory} {a : (oriental k.len).carrier}
    (ha : IsCell k.len a) (hd : (oriental k.len).dim a = l.len) :
    ∃ γ : l ⟶ k, (faceHom γ).toFun (topCell l) = a := by
  obtain ⟨s, rfl⟩ := ha
  obtain ⟨m, γ, rfl⟩ := exists_face (m := k) s
  have h₁ : (faceHom γ).toFun (topCell m) =
      DirCx.atom (DirCx.simplex_good k.len) ((incl γ).toFun (DirCx.whole m.len)) :=
    faceHom_atom γ (DirCx.whole m.len)
  have h₂ : m.len = l.len := (dim_topCell m).symm.trans
    ((NUCat.Hom.dim_map (faceHom γ) (topCell m)).symm.trans
      ((congrArg (oriental k.len).dim h₁).trans hd))
  obtain rfl : m = l := SemiSimplexCategory.ext h₂
  exact ⟨γ, h₁⟩

/-! ## Maps to the nerve of a category -/

variable {X Y : SSSet} {D : NUCat.{0}}

/-- A monomorphism is injective on simplices. -/
theorem injective_app_of_mono (i : X ⟶ Y) [Mono i] {k : SemiSimplexCategory} {x y : X.obj (op k)}
    (h : i.app (op k) x = i.app (op k) y) : x = y := by
  have e : yonedaEquiv.symm x ≫ i = yonedaEquiv.symm y ≫ i := by
    refine yonedaEquiv.injective ?_
    rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact h
  exact yonedaEquiv.symm.injective ((cancel_mono i).1 e)

/-- The value of a map to the nerve at a simplex, as a functor on an oriental. -/
def functorAt (t : X ⟶ streetNerve.obj D) {k : SemiSimplexCategory} (x : X.obj (op k)) :
    oriental k.len ⟶ D :=
  t.app (op k) x

theorem functorAt_map (t : X ⟶ streetNerve.obj D) {k l : SemiSimplexCategory} (β : l ⟶ k)
    (x : X.obj (op k)) : functorAt t (X.map β.op x) = faceHom β ≫ functorAt t x :=
  (app_map_apply t β x).trans (nerve_map β (functorAt t x))

/-- Functors on the orientals, one for each simplex and compatible with faces, are a map to the
nerve. -/
def ofFunctors (H : ∀ k : SemiSimplexCategory, X.obj (op k) → (oriental k.len ⟶ D))
    (h : ∀ (k l : SemiSimplexCategory) (β : l ⟶ k) (x : X.obj (op k)),
      H l (X.map β.op x) = faceHom β ≫ H k x) : X ⟶ streetNerve.obj D :=
  homMk (fun k x => (show (streetNerve.obj D).obj (op k) from H k x))
    fun k l β _ x => (h k l β x).trans (nerve_map β (H k x)).symm

/-! ## The category generated by the simplices -/

/-- A category with a map from `X` to its nerve. -/
structure Test (X : SSSet) where
  D : NUCat.{0}
  map : X ⟶ streetNerve.obj D

variable (X) in
/-- The terminal category. -/
noncomputable def Test.terminal : Test X where
  D := NUCat.terminal
  map := ofFunctors (fun k _ => NUCat.toTerminal (oriental k.len))
    fun _ _ _ _ => NUCat.terminal_hom_ext _ _

variable (X) in
/-- For each simplex and each arrow of its oriental the family of values in the test categories. -/
noncomputable def simplexGens : NUCat.Gens (fun i : Test X => i.D)
    (Σ k : SemiSimplexCategory, X.obj (op k) × (oriental k.len).carrier) where
  val z i := NUCat.Hom.toFun (functorAt i.map z.2.1) z.2.2
  base := Test.terminal X
  dim_val z i := (NUCat.Hom.dim_map (functorAt i.map z.2.1) z.2.2).trans
    (NUCat.Hom.dim_map (functorAt (Test.terminal X).map z.2.1) z.2.2).symm

variable (X) in
/-- **The category generated by the simplices of `X`.** -/
noncomputable def freeCat : NUCat.{0} := (simplexGens X).cat

/-- The functor that belongs to a simplex. -/
noncomputable def unitAt {k : SemiSimplexCategory} (x : X.obj (op k)) :
    oriental k.len ⟶ freeCat X :=
  (simplexGens X).lift (A := oriental k.len) (fun i => functorAt i.map x)
    (fun a => ⟨k, x, a⟩) fun _ _ => rfl

theorem unitAt_map {k l : SemiSimplexCategory} (β : l ⟶ k) (x : X.obj (op k)) :
    unitAt (X.map β.op x) = faceHom β ≫ unitAt x := by
  refine NUCat.hom_ext fun a => NUCat.Gens.ext (S := simplexGens X) fun i => ?_
  have h₁ := (simplexGens X).ev_arrow ⟨l, X.map β.op x, a⟩ i
  have h₂ := (simplexGens X).ev_arrow ⟨k, x, (faceHom β).toFun a⟩ i
  exact h₁.trans ((congrArg (fun f : oriental l.len ⟶ i.D => NUCat.Hom.toFun f a)
    (functorAt_map i.map β x)).trans h₂.symm)

theorem unitAt_map_apply {k l : SemiSimplexCategory} (β : l ⟶ k) (x : X.obj (op k))
    (a : (oriental l.len).carrier) :
    (unitAt (X.map β.op x)).toFun a = (unitAt x).toFun ((faceHom β).toFun a) :=
  congrArg (fun f : oriental l.len ⟶ freeCat X => NUCat.Hom.toFun f a) (unitAt_map β x)

/-- The functor to `D` that belongs to a map from `X` to the nerve of `D`. -/
noncomputable def desc (t : X ⟶ streetNerve.obj D) : freeCat X ⟶ D := (simplexGens X).ev ⟨D, t⟩

theorem unitAt_desc (t : X ⟶ streetNerve.obj D) {k : SemiSimplexCategory} (x : X.obj (op k)) :
    unitAt x ≫ desc t = functorAt t x :=
  NUCat.hom_ext fun a => (simplexGens X).ev_arrow ⟨k, x, a⟩ ⟨D, t⟩

/-- Functors on `freeCat X` are equal if they are equal on all simplices. -/
theorem freeCat_hom_ext {f g : freeCat X ⟶ D}
    (h : ∀ (k : SemiSimplexCategory) (x : X.obj (op k)), unitAt x ≫ f = unitAt x ≫ g) : f = g :=
  NUCat.Gens.hom_ext (S := simplexGens X) fun z =>
    congrArg (fun q : oriental z.1.len ⟶ D => NUCat.Hom.toFun q z.2.2) (h z.1 z.2.1)

/-! ## Maps with given values in dimension `n` -/

/-- **Compatible functors below `n` and compatible values for the generators of dimension `n` give a
map to the nerve of `Ch E (n + 1)`.** The orientals are polygraphs, so for each simplex there is
exactly one extension, and therefore the extensions are compatible. -/
theorem exists_map_ch {E : NUCat.{0}} {n : ℕ}
    (F : ∀ k : SemiSimplexCategory, X.obj (op k) → NUCat.Hom ((oriental k.len).below n) E)
    (φ : ∀ (k : SemiSimplexCategory) (x : X.obj (op k)),
      NUCat.GenValues (oriental k.len) (IsCell k.len) (F k x))
    (hF : ∀ (k l : SemiSimplexCategory) (β : l ⟶ k) (x : X.obj (op k))
      (a : ((oriental l.len).below n).carrier),
      (F l (X.map β.op x)).toFun a = (F k x).toFun ((NUCat.Hom.below (faceHom β) n).toFun a))
    (hφ : ∀ (k l : SemiSimplexCategory) (β : l ⟶ k) (x : X.obj (op k))
      (a : (oriental l.len).carrier) (ha : IsCell l.len a) (hd : (oriental l.len).dim a = n)
      (hd' : (oriental k.len).dim ((faceHom β).toFun a) = n),
      (φ l (X.map β.op x)).val a ha hd =
        (φ k x).val ((faceHom β).toFun a) (isCell_faceHom β ha) hd') :
    ∃ t : X ⟶ streetNerve.obj (NUCat.Ch E (n + 1)),
      ∀ (k : SemiSimplexCategory) (x : X.obj (op k)),
        ∃ H, NUCat.Extends (F k x) (φ k x) H ∧ functorAt t x = H.toCh := by
  choose H hH hu using fun (k : SemiSimplexCategory) (x : X.obj (op k)) =>
    isPolygraph_oriental k.len n E (F k x) (φ k x)
  have compat (k l : SemiSimplexCategory) (β : l ⟶ k) (x : X.obj (op k)) :
      H l (X.map β.op x) = (NUCat.Hom.below (faceHom β) (n + 1)).comp (H k x) := by
    refine Eq.symm (hu l (X.map β.op x) _ ⟨fun a ha => ?_, fun a ha hd => ?_⟩)
    · have ha' : (oriental k.len).dim ((faceHom β).toFun a) < n :=
        Nat.lt_of_le_of_lt (Nat.le_of_eq (NUCat.Hom.dim_map (faceHom β) a)) ha
      exact ((hH k x).old ((faceHom β).toFun a) ha').trans (hF k l β x ⟨a, ha⟩).symm
    · have hd' : (oriental k.len).dim ((faceHom β).toFun a) = n :=
        (NUCat.Hom.dim_map (faceHom β) a).trans hd
      exact ((hH k x).gens ((faceHom β).toFun a) (isCell_faceHom β ha) hd').trans
        (hφ k l β x a ha hd hd').symm
  exact ⟨ofFunctors (fun k x => (H k x).toCh) fun k l β x =>
    (congrArg (fun q : NUCat.Hom ((oriental l.len).below (n + 1)) E => q.toCh)
      (compat k l β x)).trans (NUCat.toCh_comp (faceHom β) (H k x)),
    fun k x => ⟨H k x, hH k x, rfl⟩⟩

/-! ## It is a polygraph -/

variable (X) in
/-- The images of the generators of the orientals. -/
def FreeGen (z : (freeCat X).carrier) : Prop :=
  ∃ (k : SemiSimplexCategory) (x : X.obj (op k)) (a : (oriental k.len).carrier),
    IsCell k.len a ∧ (unitAt x).toFun a = z

variable (X) in
/-- **The category generated by the simplices of `X` is a polygraph.** -/
theorem isPolygraph_freeCat : NUCat.IsPolygraph (freeCat X) (FreeGen X) := by
  intro n E F φ
  have hgen (k : SemiSimplexCategory) (x : X.obj (op k)) (a : (oriental k.len).carrier)
      (ha : IsCell k.len a) : FreeGen X (NUCat.Hom.toFun (unitAt x) a) := ⟨k, x, a, ha, rfl⟩
  obtain ⟨t, ht⟩ := exists_map_ch (X := X) (E := E) (n := n)
    (fun _ x => (NUCat.Hom.below (unitAt x) n).comp F)
    (fun k x => φ.pull (unitAt x) (hgen k x))
    (fun _ _ β x a => congrArg F.toFun (Subtype.ext (unitAt_map_apply β x a.1)))
    (fun _ _ β x a _ _ _ => φ.congr (unitAt_map_apply β x a) _ _ _ _)
  obtain ⟨G, hG⟩ := NUCat.exists_toCh (desc t)
  -- on each simplex, `G` is the extension
  have key (k : SemiSimplexCategory) (x : X.obj (op k)) :
      NUCat.Extends ((NUCat.Hom.below (unitAt x) n).comp F) (φ.pull (unitAt x) (hgen k x))
        ((NUCat.Hom.below (unitAt x) (n + 1)).comp G) := by
    obtain ⟨H, h₁, h₂⟩ := ht k x
    have e : (NUCat.Hom.below (unitAt x) (n + 1)).comp G = H :=
      NUCat.toCh_injective ((NUCat.toCh_comp (unitAt x) G).trans
        ((congrArg (fun q : freeCat X ⟶ NUCat.Ch E (n + 1) => unitAt x ≫ q) hG).trans
          ((unitAt_desc t x).trans h₂)))
    rw [e]
    exact h₁
  refine ⟨G, ⟨fun z hz => ?_, ?_⟩, fun G' hG' => ?_⟩
  · have e : ((freeCat X).belowLE (Nat.le_succ n)).comp G = F := by
      refine NUCat.toCh_injective (freeCat_hom_ext fun k x => ?_)
      have e' : (NUCat.Hom.below (unitAt x) n).comp
          (((freeCat X).belowLE (Nat.le_succ n)).comp G) =
            (NUCat.Hom.below (unitAt x) n).comp F :=
        NUCat.Hom.ext (funext fun a => (key k x).old a.1 a.2)
      exact (NUCat.toCh_comp (unitAt x) _).symm.trans
        ((congrArg (fun q : NUCat.Hom ((oriental k.len).below n) E => q.toCh) e').trans
          (NUCat.toCh_comp (unitAt x) F))
    exact congrFun (congrArg NUCat.Hom.toFun e) ⟨z, hz⟩
  · rintro z ⟨k, x, a, ha, rfl⟩ hd
    exact (key k x).gens a ha ((NUCat.Hom.dim_map (unitAt x) a).symm.trans hd)
  · refine NUCat.toCh_injective (freeCat_hom_ext fun k x => ?_)
    obtain ⟨_, -, hu⟩ := isPolygraph_oriental k.len n E _ (φ.pull (unitAt x) (hgen k x))
    have e : (NUCat.Hom.below (unitAt x) (n + 1)).comp G' =
        (NUCat.Hom.below (unitAt x) (n + 1)).comp G :=
      (hu _ (hG'.pull (unitAt x) (hgen k x))).trans (hu _ (key k x)).symm
    exact (NUCat.toCh_comp (unitAt x) G').symm.trans
      ((congrArg (fun q : NUCat.Hom ((oriental k.len).below (n + 1)) E => q.toCh) e).trans
        (NUCat.toCh_comp (unitAt x) G))

/-! ## The generators are the simplices -/

/-- The generator that belongs to a simplex. -/
noncomputable def cell {k : SemiSimplexCategory} (x : X.obj (op k)) : (freeCat X).carrier :=
  (unitAt x).toFun (topCell k)

theorem dim_cell {k : SemiSimplexCategory} (x : X.obj (op k)) : (freeCat X).dim (cell x) = k.len :=
  (NUCat.Hom.dim_map (unitAt x) (topCell k)).trans (dim_topCell k)

theorem exists_cell {z : (freeCat X).carrier} (hz : FreeGen X z) :
    ∃ (k : SemiSimplexCategory) (x : X.obj (op k)), cell x = z := by
  obtain ⟨k, x, a, ha, rfl⟩ := hz
  obtain ⟨m, hm⟩ : ∃ m : SemiSimplexCategory, (oriental k.len).dim a = m.len :=
    ⟨SemiSimplexCategory.mk ((oriental k.len).dim a), rfl⟩
  obtain ⟨γ, hγ⟩ := exists_faceHom_topCell (l := m) ha hm
  exact ⟨m, X.map γ.op x, (unitAt_map_apply γ x (topCell m)).trans
    (congrArg (NUCat.Hom.toFun (unitAt x)) hγ)⟩

/-- The generator `a` of the simplex `x` is the simplex `x₀`. -/
def Meets {k₀ : SemiSimplexCategory} (x₀ : X.obj (op k₀)) {k : SemiSimplexCategory}
    (x : X.obj (op k)) (a : (oriental k.len).carrier) : Prop :=
  ∃ α : k₀ ⟶ k, X.map α.op x = x₀ ∧ (faceHom α).toFun (topCell k₀) = a

theorem meets_map {k₀ : SemiSimplexCategory} (x₀ : X.obj (op k₀)) {k l : SemiSimplexCategory}
    (β : l ⟶ k) (x : X.obj (op k)) {a : (oriental l.len).carrier} (ha : IsCell l.len a)
    (hd : (oriental l.len).dim a = k₀.len) :
    Meets x₀ (X.map β.op x) a ↔ Meets x₀ x ((faceHom β).toFun a) := by
  constructor
  · rintro ⟨α, h₁, h₂⟩
    exact ⟨α ≫ β, (map_op_comp X α β x).trans h₁,
      (faceHom_comp α β (topCell k₀)).trans (congrArg (NUCat.Hom.toFun (faceHom β)) h₂)⟩
  · rintro ⟨α, h₁, h₂⟩
    obtain ⟨γ, hγ⟩ := exists_faceHom_topCell (l := k₀) ha hd
    have e : α = γ ≫ β := eq_of_faceHom_topCell (h₂.trans
      ((congrArg (NUCat.Hom.toFun (faceHom β)) hγ).symm.trans (faceHom_comp γ β (topCell k₀)).symm))
    rw [e] at h₁
    exact ⟨γ, (map_op_comp X γ β x).symm.trans h₁, hγ⟩

/-- 1 if `p` holds, and 0 otherwise. -/
noncomputable def indicator (p : Prop) : ℤ := @ite ℤ p (Classical.propDecidable p) 1 0

theorem indicator_of {p : Prop} (h : p) : indicator p = 1 := ite_eq_left h

theorem of_indicator {p : Prop} (h : indicator p = 1) : p := by
  refine Classical.byContradiction fun hp => ?_
  have h₀ : indicator p = 0 := ite_eq_right hp
  exact zero_ne_one (h₀.symm.trans h)

/-- The value 1 at the simplex `x₀` and 0 at all others of its dimension. -/
noncomputable def indicatorValues {k₀ : SemiSimplexCategory} (x₀ : X.obj (op k₀))
    (k : SemiSimplexCategory) (x : X.obj (op k)) :
    NUCat.GenValues (oriental k.len) (IsCell k.len)
      (EM.ofBelow ℤ k₀.len (oriental k.len)) where
  val a _ _ := EM.mk k₀.len (indicator (Meets x₀ x a)) fun h => absurd h (Nat.lt_irrefl _)
  dim_val _ _ _ := EM.cat_dim_mk _ _ _
  bd_val a _ hd e j hj := by
    have h₁ := (EM ℤ k₀.len).dim_bd e j
      (EM.mk k₀.len (indicator (Meets x₀ x a)) fun h => absurd h (Nat.lt_irrefl _))
    have h₂ := EM.cat_dim_mk (n := k₀.len) k₀.len (indicator (Meets x₀ x a))
      fun h => absurd h (Nat.lt_irrefl _)
    have h₃ := (EM.ofBelow ℤ k₀.len (oriental k.len)).dim_map ((oriental k.len).lowBd hj e a)
    have h₄ := (oriental k.len).below_dim ((oriental k.len).lowBd hj e a)
    have h₅ : (oriental k.len).dim ((oriental k.len).lowBd hj e a).1 =
        min j ((oriental k.len).dim a) := (oriental k.len).dim_bd e j a
    exact EM.eq_of_dim_lt
      (x := (EM ℤ k₀.len).str.bd e j
        (EM.mk k₀.len (indicator (Meets x₀ x a)) fun h => absurd h (Nat.lt_irrefl _)))
      (y := (EM.ofBelow ℤ k₀.len (oriental k.len)).toFun ((oriental k.len).lowBd hj e a))
      (by omega) (by omega)

/-- **Different simplices of the same dimension give different generators.** -/
theorem cell_injective {k₀ : SemiSimplexCategory} {x y : X.obj (op k₀)} (h : cell x = cell y) :
    x = y := by
  obtain ⟨t, ht⟩ := exists_map_ch (X := X) (E := EM ℤ k₀.len) (n := k₀.len)
    (fun k _ => EM.ofBelow ℤ k₀.len (oriental k.len)) (indicatorValues x)
    (fun _ _ β _ a => EM.ext (NUCat.Hom.dim_map (NUCat.Hom.below (faceHom β) k₀.len) a).symm rfl)
    (fun _ _ β z _ ha hd _ => EM.ext rfl
      (congrArg indicator (propext (meets_map x β z ha hd))))
  have hlt : (oriental k₀.len).dim (topCell k₀) < k₀.len + 1 :=
    Nat.lt_succ_of_le (Nat.le_of_eq (dim_topCell k₀))
  let v (z : X.obj (op k₀)) : (EM ℤ k₀.len).carrier :=
    EM.mk k₀.len (indicator (Meets x z (topCell k₀))) fun h => absurd h (Nat.lt_irrefl _)
  have hv (z : X.obj (op k₀)) : NUCat.Hom.toFun (desc t) (cell z) =
      (NUCat.intoCh (EM ℤ k₀.len) (k₀.len + 1)).toFun (v z) := by
    obtain ⟨H, h₁, h₂⟩ := ht k₀ z
    exact (congrArg (fun q : oriental k₀.len ⟶ NUCat.Ch (EM ℤ k₀.len) (k₀.len + 1) =>
      NUCat.Hom.toFun q (topCell k₀)) ((unitAt_desc t z).trans h₂)).trans
        ((NUCat.toCh_of_lt H hlt).trans
          (congrArg (NUCat.intoCh (EM ℤ k₀.len) (k₀.len + 1)).toFun
            (h₁.gens (topCell k₀) (isCell_topCell k₀) (dim_topCell k₀))))
  have dv (z : X.obj (op k₀)) : (EM ℤ k₀.len).dim (v z) < k₀.len + 1 :=
    Nat.lt_succ_of_le (Nat.le_of_eq (EM.cat_dim_mk _ _ _))
  have e : v x = v y := NUCat.intoCh_injective (dv x) (dv y)
    ((hv x).symm.trans ((congrArg (NUCat.Hom.toFun (desc t)) h).trans (hv y)))
  have hx : Meets x x (topCell k₀) := ⟨𝟙 k₀, map_op_id X x, faceHom_id (topCell k₀)⟩
  have e' : indicator (Meets x x (topCell k₀)) = indicator (Meets x y (topCell k₀)) :=
    congrArg EM.val e
  obtain ⟨α, h₁, h₂⟩ := of_indicator (e'.symm.trans (indicator_of hx))
  have hα : α = 𝟙 k₀ := eq_of_faceHom_topCell (h₂.trans (faceHom_id (topCell k₀)).symm)
  rw [hα] at h₁
  exact h₁.symm.trans (map_op_id X y)

end SSSet

/-! ## The adjunction -/

namespace Polygraph

open SSSet

variable {X Y : SSSet} {Z : Polygraph.{0}}

/-- The polygraph whose generators are the simplices of `X`. -/
noncomputable def ofSSSet (X : SSSet) : Polygraph.{0} :=
  ⟨freeCat X, FreeGen X, isPolygraph_freeCat X⟩

/-- The map of polygraphs that belongs to a simplex. -/
noncomputable def unitHom {k : SemiSimplexCategory} (x : X.obj (op k)) :
    orientals.obj k ⟶ ofSSSet X :=
  (⟨unitAt x, fun a ha => ⟨k, x, a, ha, rfl⟩⟩ : Polygraph.Hom (orientals.obj k) (ofSSSet X))

theorem unitHom_map {k l : SemiSimplexCategory} (β : l ⟶ k) (x : X.obj (op k)) :
    unitHom (X.map β.op x) = orientals.map β ≫ unitHom x := hom_ext (unitAt_map β x)

/-- The map from `X` to the nerve of its polygraph. -/
noncomputable def unit (X : SSSet) : X ⟶ nerve.obj (ofSSSet X) :=
  homMk (fun k x => (show (nerve.obj (ofSSSet X)).obj (op k) from unitHom x))
    fun _ _ β _ x => unitHom_map β x

/-- The value of a map to the nerve at a simplex, as a map of polygraphs. -/
def polyAt (t : X ⟶ nerve.obj Z) {k : SemiSimplexCategory} (x : X.obj (op k)) :
    orientals.obj k ⟶ Z :=
  t.app (op k) x

theorem functorAt_toNerve (t : X ⟶ nerve.obj Z) {k : SemiSimplexCategory} (x : X.obj (op k)) :
    functorAt (t ≫ toNerve Z) x = (polyAt t x).functor := rfl

/-- The map of polygraphs that belongs to a map from `X` to the nerve of `Z`. -/
noncomputable def descHom (t : X ⟶ nerve.obj Z) : ofSSSet X ⟶ Z :=
  (⟨desc (t ≫ toNerve Z), by
    rintro _ ⟨k, x, a, ha, rfl⟩
    have e : NUCat.Hom.toFun (desc (t ≫ toNerve Z)) (NUCat.Hom.toFun (unitAt x) a) =
        NUCat.Hom.toFun (polyAt t x).functor a :=
      congrArg (fun q : oriental k.len ⟶ Z.cat => NUCat.Hom.toFun q a)
        ((unitAt_desc (t ≫ toNerve Z) x).trans (functorAt_toNerve t x))
    exact (congrArg Z.gen e).mpr ((polyAt t x).map_gen a ha)⟩ : Polygraph.Hom (ofSSSet X) Z)

theorem unitHom_descHom (t : X ⟶ nerve.obj Z) {k : SemiSimplexCategory} (x : X.obj (op k)) :
    unitHom x ≫ descHom t = polyAt t x :=
  hom_ext ((unitAt_desc (t ≫ toNerve Z) x).trans (functorAt_toNerve t x))

theorem polyAt_unit (f : ofSSSet X ⟶ Z) {k : SemiSimplexCategory} (x : X.obj (op k)) :
    polyAt (unit X ≫ nerve.map f) x = unitHom x ≫ f := rfl

/-- **Maps of polygraphs from `ofSSSet X` to `Z` are the maps from `X` to the nerve of `Z`.** -/
noncomputable def ofSSSetEquiv (X : SSSet) (Z : Polygraph.{0}) :
    (ofSSSet X ⟶ Z) ≃ (X ⟶ nerve.obj Z) where
  toFun f := unit X ≫ nerve.map f
  invFun t := descHom t
  left_inv f := hom_ext (freeCat_hom_ext fun k x =>
    congrArg (fun q : orientals.obj k ⟶ Z => q.functor)
      ((unitHom_descHom (unit X ≫ nerve.map f) x).trans (polyAt_unit f x)))
  right_inv t := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x =>
    (polyAt_unit (descHom t) (k := k.unop) x).trans (unitHom_descHom t (k := k.unop) x))

theorem ofSSSetEquiv_comp {Z Z' : Polygraph.{0}} (h : ofSSSet X ⟶ Z) (g : Z ⟶ Z') :
    ofSSSetEquiv X Z' (h ≫ g) = ofSSSetEquiv X Z h ≫ nerve.map g := by
  have e : unit X ≫ nerve.map (h ≫ g) = (unit X ≫ nerve.map h) ≫ nerve.map g := by
    rw [Functor.map_comp, Category.assoc]
  exact e

/-- The functor from semi-simplicial sets to polygraphs. -/
noncomputable def realize : SSSet ⥤ Polygraph.{0} :=
  Adjunction.leftAdjointOfEquiv (G := nerve) (F_obj := ofSSSet) ofSSSetEquiv
    fun _ _ _ g h => ofSSSetEquiv_comp h g

/-- **It is left adjoint to the nerve.** -/
noncomputable def realizeAdj : realize ⊣ nerve :=
  Adjunction.adjunctionOfEquivLeft (G := nerve) (F_obj := ofSSSet) ofSSSetEquiv
    fun _ _ _ g h => ofSSSetEquiv_comp h g

instance isRightAdjoint_nerve : nerve.IsRightAdjoint := ⟨⟨realize, ⟨realizeAdj⟩⟩⟩

/-! ## Monomorphisms go to cofibrations -/

/-- The generator of `x` goes to the generator of the image of `x`. -/
theorem realize_map_cell (i : X ⟶ Y) {k : SemiSimplexCategory} (x : X.obj (op k)) :
    NUCat.Hom.toFun (realize.map i).functor (cell x) = cell (i.app (op k) x) := by
  have h : ofSSSetEquiv X (ofSSSet Y) (realize.map i) =
      i ≫ ofSSSetEquiv Y (ofSSSet Y) (𝟙 (ofSSSet Y)) :=
    Equiv.apply_symm_apply (ofSSSetEquiv X (ofSSSet Y)) _
  have h' : unitHom x ≫ (show ofSSSet X ⟶ ofSSSet Y from realize.map i) =
      unitHom (i.app (op k) x) ≫ 𝟙 (ofSSSet Y) := app_congr h (op k) x
  exact congrArg (fun q : orientals.obj k ⟶ ofSSSet Y =>
    NUCat.Hom.toFun q.functor (topCell k)) h'

theorem cofibration_realize (i : X ⟶ Y) [Mono i] : Cofibration (realize.map i) := by
  intro z w hz hw h
  obtain ⟨k, x, rfl⟩ := exists_cell (X := X) hz
  obtain ⟨l, y, rfl⟩ := exists_cell (X := X) hw
  have h₁ : cell (i.app (op k) x) = cell (i.app (op l) y) :=
    (realize_map_cell i x).symm.trans (h.trans (realize_map_cell i y))
  have e : k.len = l.len := (dim_cell (i.app (op k) x)).symm.trans
    ((congrArg (freeCat Y).dim h₁).trans (dim_cell (i.app (op l) y)))
  obtain rfl : k = l := SemiSimplexCategory.ext e
  exact congrArg cell (injective_app_of_mono i (cell_injective h₁))

section Closure

variable {P Q R : Polygraph.{u}}

theorem Cofibration.comp {i : P ⟶ Q} {j : Q ⟶ R} (hi : Cofibration i) (hj : Cofibration j) :
    Cofibration (i ≫ j) := fun x y hx hy h =>
  hi x y hx hy (hj _ _ (i.map_gen x hx) (i.map_gen y hy) h)

theorem Cofibration.of_comp {i : P ⟶ Q} {j : Q ⟶ R} (h : Cofibration (i ≫ j)) : Cofibration i :=
  fun x y hx hy e => h x y hx hy (congrArg j.functor.toFun e)

theorem cofibration_of_isIso (i : P ⟶ Q) [IsIso i] : Cofibration i := by
  refine Cofibration.of_comp (j := inv i) ?_
  rw [IsIso.hom_inv_id]
  exact fun _ _ _ _ h => h

end Closure

/-- **Every left adjoint of the nerve takes monomorphisms to cofibrations.** -/
theorem cofibration_map_of_mono {L : SSSet ⥤ Polygraph.{0}} (adj : L ⊣ nerve) (i : X ⟶ Y)
    [Mono i] : Cofibration (L.map i) := by
  have h₁ : L.map i ≫ (adj.leftAdjointUniq realizeAdj).hom.app Y =
      (adj.leftAdjointUniq realizeAdj).hom.app X ≫ realize.map i :=
    (adj.leftAdjointUniq realizeAdj).hom.naturality i
  have h₂ : Cofibration (L.map i ≫ (adj.leftAdjointUniq realizeAdj).hom.app Y) := by
    rw [h₁]
    exact Cofibration.comp (cofibration_of_isIso _) (cofibration_realize i)
  exact h₂.of_comp

end Polygraph

end HenryConjecture641.Lib
