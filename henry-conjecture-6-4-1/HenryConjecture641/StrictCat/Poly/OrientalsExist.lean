/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.Poly.Bridge
public import HenryConjecture641.StrictCat.Poly.OrientalsTable
public import HenryConjecture641.StrictCat.Poly.PolyNerve

/-!
# The orientals of the library are the orientals in the statement of the conjecture

* `Polygraph.ofLib`: polygraphs of the library as polygraphs in the sense of `Defs.lean`. The
  functor is the identity on arrows and on generators.
* `orientals`: the orientals with the face maps, carried over by this functor.
* `isOrientals`: they satisfy `IsOrientals`, with the tables of `OrientalsTable.lean`. So a functor
  as the statement describes it exists.
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory

namespace HenryConjecture641

universe u

/-! ## From the library to the statement -/

/-- A polygraph of the library as a polygraph in the sense of the statement. -/
def Polygraph.ofLibObj (X : Lib.Polygraph.{u}) : Polygraph.{u} where
  cat := NUCat.ofLib X.cat
  gen := X.gen
  isPolygraph := (NUCat.isPolygraph_toLib_iff (C := NUCat.ofLib X.cat)).1 X.isPoly

/-- The same for maps. -/
def Polygraph.ofLibMap {X Y : Lib.Polygraph.{u}} (f : X ⟶ Y) :
    Polygraph.Hom (Polygraph.ofLibObj X) (Polygraph.ofLibObj Y) where
  functor := NUCat.Hom.ofLib (C := NUCat.ofLib X.cat) (D := NUCat.ofLib Y.cat) f.functor
  map_gen := f.map_gen

/-- Polygraphs of the library as polygraphs in the sense of the statement. -/
def Polygraph.ofLib : Lib.Polygraph.{u} ⥤ Polygraph.{u} where
  obj := Polygraph.ofLibObj
  map f := Polygraph.ofLibMap f
  map_id _ := rfl
  map_comp _ _ := rfl

/-! ## The orientals -/

/-- The orientals with the face maps, `[n] ↦ O_n`. -/
def orientals : SemiSimplexCategory ⥤ Polygraph.{0} :=
  Lib.Polygraph.orientals ⋙ Polygraph.ofLib

/-- The table of an arrow of the `n`-th oriental. -/
def orientalTable (n : SemiSimplexCategory) (a : (orientals.obj n).cat.carrier) : Table n.len :=
  table (show (Lib.DirCx.simplex n.len).Cell from a)

/-- The table of a generator. -/
theorem table_atom {n : ℕ} (s : Finset (Fin (n + 1))) (hs : s.Nonempty) :
    table (n := n) (Lib.DirCx.atom (Lib.DirCx.simplex_good n) ⟨s, hs⟩) = atom s :=
  (congrArg (table (n := n))
    (Lib.DirCx.atom_simplexOn (Lib.DirCx.simplex_good n) ⟨s, hs⟩)).trans
    (table_simplexAtom s hs)

/-- **The orientals of the library are orientals in the sense of the statement.** -/
theorem isOrientals : IsOrientals orientals orientalTable where
  injective n := table_injective (n := n.len)
  isCell_iff n t := isCell_iff_table (n := n.len) t
  src n k a := table_cut (n := n.len) false k a
  tgt n k a := table_cut (n := n.len) true k a
  comp n k a b h e s := table_comp (n := n.len) k a b h e s
  gen_iff n a := by
    constructor
    · rintro ⟨b, e⟩
      exact ⟨b.1, b.2, (congrArg (orientalTable n) e.symm).trans (table_atom b.1 b.2)⟩
    · rintro ⟨s, hs, e⟩
      exact ⟨⟨s, hs⟩, table_injective (n := n.len) ((table_atom s hs).trans e.symm)⟩
  face m n f a s hs e := by
    have ha : a = Lib.DirCx.atom (Lib.DirCx.simplex_good m.len) ⟨s, hs⟩ :=
      table_injective (n := m.len) (e.trans (table_atom s hs).symm)
    have h₁ : (orientals.map f).functor.toFun a = Lib.DirCx.atom
        (Lib.DirCx.simplex_good n.len)
        ⟨s.map (SemiSimplexCategory.homEquiv f).toEmbedding, hs.map⟩ :=
      (congrArg (orientals.map f).functor.toFun ha).trans
        ((Lib.DirCx.simplexIncl (SemiSimplexCategory.homEquiv f)).functor_atom
          (Lib.DirCx.simplex_good m.len) (Lib.DirCx.simplex_good n.len) ⟨s, hs⟩)
    exact (congrArg (orientalTable n) h₁).trans (table_atom _ hs.map)

/-- The orientals exist. -/
theorem exists_isOrientals : ∃ O c, IsOrientals O c := ⟨orientals, orientalTable, isOrientals⟩

end HenryConjecture641
