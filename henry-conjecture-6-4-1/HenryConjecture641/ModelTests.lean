/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.Poly.BridgePoly
public import HenryConjecture641.StrictCat.Poly.BridgeSSet
public import HenryConjecture641.StrictCat.Poly.FibrantEM
public import HenryConjecture641.StrictCat.Poly.NerveKeeps
public import Mathlib.Data.Fin.VecNotation

/-!
# Tests for the definitions in the statement of Henry's Conjecture 6.4.1

Each test excludes some wrong definitions.

* *Orientals.* The atom of the edge `01` goes from the vertex `0` to the vertex `1`. The atom of the
  triangle goes from the edge `02` to the edges `01` and `12`, which is R. Street's direction. The
  atoms of all faces satisfy `IsCell`, in every dimension; the table of the edge with its two halves
  exchanged doesn't.
* *Polygraphs.* The empty category is a polygraph without generators. A category that has two
  arrows of dimension 0, but no generators, is not a polygraph.
* *Maps.* Identities of fibrant objects are acyclic fibrations, and the identity functor is a
  Quillen equivalence.
* *Anodyne maps and fibrant objects.* The horns of the orientals are included by anodyne maps. For
  an abelian group `A` the polygraph of the following category is fibrant: one arrow in each
  dimension below `n`, and one for each element of `A` in each dimension from `n` on. The fibrant
  semi-simplicial sets are the Kan complexes. These three are theorems of the library.
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory

namespace HenryConjecture641

/-! ## The orientals -/

/-- The arrow `01` starts at `0` and ends at `1`. -/
theorem atom_edge :
    atom (n := 1) {0, 1} false {0} = 1 ∧ atom (n := 1) {0, 1} false {1} = 0 ∧
    atom (n := 1) {0, 1} true {0} = 0 ∧ atom (n := 1) {0, 1} true {1} = 1 := by
  decide

/-- The 2-cell of the triangle starts at the edge `02`. -/
theorem atom_triangle_src :
    atom (n := 2) {0, 1, 2} false {0, 2} = 1 ∧ atom (n := 2) {0, 1, 2} false {0, 1} = 0 ∧
    atom (n := 2) {0, 1, 2} false {1, 2} = 0 := by
  decide

/-- It ends at the edge `01`, followed by the edge `12`. -/
theorem atom_triangle_tgt :
    atom (n := 2) {0, 1, 2} true {0, 2} = 0 ∧ atom (n := 2) {0, 1, 2} true {0, 1} = 1 ∧
    atom (n := 2) {0, 1, 2} true {1, 2} = 1 := by
  decide

/-- The atom of the edge is an arrow. -/
theorem isCell_atom_edge : IsCell (atom (n := 1) {0, 1}) := ⟨by decide, by decide, by decide⟩

/-- So is the atom of the triangle. -/
theorem isCell_atom_triangle : IsCell (atom (n := 2) {0, 1, 2}) :=
  ⟨by decide, by decide, by decide⟩

/-- **The atom of every face is an arrow**, in every dimension. -/
theorem isCell_atom {n : ℕ} (s : Finset (Fin (n + 1))) (hs : s.Nonempty) : IsCell (atom s) := by
  rw [← table_simplexAtom s hs]
  exact isCell_table _

/-- The edge with its two ends exchanged is no arrow: the direction matters. -/
theorem not_isCell_reversed : ¬ IsCell (n := 1) fun e a => atom {0, 1} (!e) a := fun h => by
  have h' := h.boundary true {0} (by decide)
  revert h'
  decide

/-- The source of the triangle in dimension 1 is the atom of the edge `02`. -/
theorem cut_atom_triangle : cut (n := 2) false 1 (atom {0, 1, 2}) = atom {0, 2} := by
  decide

/-! ## Categories and polygraphs -/

/-- The category without arrows. -/
def emptyCat : NUCat.{0} where
  carrier := Empty
  str :=
    { src := fun _ x => x
      tgt := fun _ x => x
      comp := fun _ x _ _ => x
      exists_dim := fun x => x.elim
      src_src_lt := fun x => x.elim
      src_tgt_lt := fun x => x.elim
      tgt_src_lt := fun x => x.elim
      tgt_tgt_lt := fun x => x.elim
      src_src_ge := fun x => x.elim
      src_tgt_ge := fun x => x.elim
      tgt_src_ge := fun x => x.elim
      tgt_tgt_ge := fun x => x.elim
      src_comp_self := fun _ x => x.elim
      comp_tgt_self := fun _ x => x.elim
      src_comp := fun _ x => x.elim
      tgt_comp := fun _ x => x.elim
      src_comp_gt := fun x => x.elim
      tgt_comp_gt := fun x => x.elim
      assoc := fun _ x => x.elim
      assoc' := fun _ x => x.elim
      interchange := fun x => x.elim }
  src_dim _ _ x := x.elim
  tgt_dim _ _ x := x.elim
  comp_dim _ _ _ x := x.elim

/-- It is a polygraph without generators. -/
theorem emptyCat_isPolygraph : emptyCat.IsPolygraph fun _ => False := fun _ _ _ _ _ =>
  ⟨⟨fun x => x.1.elim, fun _ x => x.1.elim, fun _ x => x.1.elim, fun _ x => x.1.elim,
    fun _ x => x.1.elim⟩, ⟨fun x => x.1.elim, fun x => x.1.elim⟩,
    fun _ _ => NUCat.HomBelow.ext (funext fun x => x.1.elim)⟩

/-- **A category with two arrows of dimension 0 is no polygraph without generators**: there would be
only one functor on its arrows of dimension 0, but there is one for each arrow of dimension 0 of the
target. Here the target is the category itself, and it has two such arrows. -/
theorem not_isPolygraph_of_two {X : NUCat.{0}} {a b : X.carrier} (ha : X.str.HasDim 0 a)
    (hb : X.str.HasDim 0 b) (hab : a ≠ b) : ¬ X.IsPolygraph fun _ => False := fun h => by
  obtain ⟨F', -, hF'⟩ := h 0 X ⟨fun x => x.1, fun _ _ _ e => e, fun _ _ _ e => e,
    fun _ _ _ _ h e => ⟨h, e⟩, fun _ _ h => h⟩ (fun _ hx _ => hx.elim) (fun _ hx _ => hx.elim)
  -- an arrow of dimension 0 is all its ends, so constant maps to `a` and to `b` are functors
  have con (c : X.carrier) (hc : X.str.HasDim 0 c) : ∃ G : X.HomBelow X 1, ∀ x, G.toFun x = c := by
    have hs (k : ℕ) : X.str.src k c = c := by
      have e := X.str.src_src_ge c (Nat.zero_le k)
      rwa [hc.1] at e
    have ht (k : ℕ) : X.str.tgt k c = c := by
      have e := X.str.tgt_src_ge c (Nat.zero_le k)
      rwa [hc.1] at e
    have hcomp (k : ℕ) : ∃ h' : X.str.tgt k c = X.str.src k c, c = X.str.comp k c c h' := by
      refine ⟨(ht k).trans (hs k).symm, ?_⟩
      have e := X.str.src_comp_self k c (by rw [hs k, ht k])
      have e' (d : X.carrier) (hd : d = c) (q : X.str.tgt k d = X.str.src k c)
          (q' : X.str.tgt k c = X.str.src k c) : X.str.comp k d c q = X.str.comp k c c q' := by
        subst hd
        rfl
      exact e.symm.trans (e' _ (hs k) _ _)
    refine ⟨⟨fun _ => c, fun k _ _ _ => (hs k).symm, fun k _ _ _ => (ht k).symm,
      fun k _ _ _ _ _ => hcomp k, fun m x hx => ?_⟩, fun _ => rfl⟩
    obtain ⟨m', hm', hx'⟩ := x.2
    have : m = 0 := by
      rcases Nat.lt_trichotomy m m' with l | l | l
      · exact absurd hx.1 (hx'.2 m l)
      · omega
      · exact absurd hx'.1 (hx.2 m' l)
    subst this
    exact hc
  obtain ⟨Ga, ga⟩ := con a ha
  obtain ⟨Gb, gb⟩ := con b hb
  have ea := hF' Ga ⟨fun x => absurd x.2 (by rintro ⟨m, hm, -⟩; omega), fun _ hx => hx.elim⟩
  have eb := hF' Gb ⟨fun x => absurd x.2 (by rintro ⟨m, hm, -⟩; omega), fun _ hx => hx.elim⟩
  have e := congrArg (fun G : X.HomBelow X 1 => G.toFun ⟨a, 0, Nat.zero_lt_one, ha⟩)
    (ea.trans eb.symm)
  exact hab ((ga _).symm.trans (e.trans (gb _)))

/-! ## Maps -/

/-- Identities of fibrant objects are acyclic fibrations. -/
theorem acyclicFib_id {C : Type*} [Category* C] (M : ModelData C)
    (X : M.Fibrant.FullSubcategory) : M.acyclicFib (𝟙 X) :=
  ⟨MorphismProperty.rlp_of_isIso (T := M.anodyne) (𝟙 X.obj),
    MorphismProperty.rlp_of_isIso (T := M.cof) (𝟙 X.obj)⟩

/-- The identity is a Quillen equivalence. -/
theorem isQuillenEquivalence_id {C : Type*} [Category* C] (M : ModelData C) :
    ModelData.IsQuillenEquivalence M M (Adjunction.id (C := C)) := by
  refine ⟨⟨fun _ _ _ h => h, fun _ h => h, fun _ _ _ _ _ h => h⟩, ?_⟩
  exact inferInstanceAs (LocalizerMorphism.id M.acyclicFib).IsLocalizedEquivalence

/-! ## Anodyne maps and fibrant objects -/

/-- An anodyne map of the library is a generating anodyne map in the statement. -/
theorem anodyne_ofLib {L M : Lib.Polygraph.{0}} (i : L ⟶ M) {n : ℕ} {x t : M.cat.carrier}
    (hi : Lib.Polygraph.Anodyne i n x t) :
    Polygraph.modelData.anodyne (Polygraph.ofLib.map i) :=
  ⟨n, x, t, (Polygraph.anodyne_toLib_iff (Polygraph.ofLib.map i) n x t).1 hi⟩

/-- **The horns are anodyne.** The part of the oriental of dimension `n + 1` that belongs to the
horn of the vertex `k` is included by a generating anodyne map. By `Lib.SSSet.anodyne_partHom`
the two generators that are added are the facet opposite to `k` and the top cell, and this facet
occurs once in one end of the top cell. -/
theorem anodyne_horn {n : ℕ} (k : Fin (n + 2)) :
    Polygraph.modelData.anodyne (Polygraph.ofLib.map
      (Lib.SSSet.partHom (Lib.SSSet.avoiding (n + 1) {i | i ≠ k}))) :=
  anodyne_ofLib _ (Lib.SSSet.anodyne_partHom k)

/-- **A fibrant polygraph**: the polygraph `ofCat` of the category that has one arrow in each
dimension below `n` and one arrow for each element of `A` in each dimension from `n` on. This
polygraph has one generator for each pair of ends and each arrow of the category between their
images. -/
theorem fibrant_EM (A : Type) [AddCommGroup A] (n : ℕ) :
    Polygraph.modelData.Fibrant
      (Polygraph.ofLib.obj (Lib.Polygraph.ofCat (Lib.EM A n))) :=
  Polygraph.fibrant_ofLib (Lib.Polygraph.fibrant_ofCat_EM A n)

/-- **The fibrant semi-simplicial sets are the Kan complexes.** The library defines them with its
own horns; both definitions of a horn agree by `SSSet.horn_eq`. -/
theorem fibrant_iff_kan (X : SSSet) : SSSet.modelData.Fibrant X ↔ Lib.SSSet.Kan X :=
  SSSet.fibrant_iff_kan

end HenryConjecture641
