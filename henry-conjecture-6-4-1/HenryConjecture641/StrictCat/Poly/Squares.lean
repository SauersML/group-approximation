/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.Poly.Extend
public import HenryConjecture641.StrictCat.Poly.PolyCat
public import HenryConjecture641.StrictCat.Roof

/-!
# Completing squares of polygraphs

An acyclic fibration `s : X ⟶ Z` of polygraphs and a map `f : Y ⟶ Z` can be completed to a
commutative square with an acyclic fibration on the opposite side
(`Polygraph.AcyclicFib.exists_square`). For fibrant polygraphs this is `Polygraph.acyclicFib_pull`,
the condition under which every morphism of the localization is a roof.

The new corner is not claimed to be the pullback of polygraphs. It is the following polygraph `W`.
Take the pullback `P` of the free categories. Over each pair `(y, x)` of generators in `P`, and for
all possible ends, `W` has one generator. A map from `L` to `W` and a map from `M` to `Y` that fit
together give first a map from `M` to `X`, because `s` is an acyclic fibration, then a functor from
`M` to `P`, and then a map from `M` to `W` by `NUCat.IsPolygraph.exists_lift`.
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory

namespace HenryConjecture641.Lib

universe u

namespace Polygraph

variable {X Y Z : Polygraph.{u}} (f : Y ⟶ Z) (s : X ⟶ Z)

/-- The pullback of the free categories. -/
def corner : NUCat.{u} := NUCat.pb (C := Y.cat) (E := X.cat) (B := Z.cat) f.functor s.functor

/-- The pairs of generators. -/
def cornerGen (z : (corner f s).carrier) : Prop := Y.gen z.1.1 ∧ X.gen z.1.2

/-- The functor from the category without arrows. -/
def cornerStart : NUCat.Hom NUCat.nothing.{u} (corner f s) := NUCat.ofNothing NUCat.nothing_elim

/-- One generator over each pair of generators, for all possible ends. -/
noncomputable def square : Polygraph.{u} where
  cat := NUCat.Cells.cat (cornerStart f s) (cornerGen f s)
  gen := NUCat.Cells.Gen (cornerStart f s) (cornerGen f s) fun _ => True
  isPoly := NUCat.Cells.isPolygraph (NUCat.isPolygraph_of_empty NUCat.nothing_elim _)

/-- The functor from the free category on the new corner to the pullback of the free categories. -/
noncomputable def squareTo : NUCat.Hom (square f s).cat (corner f s) :=
  NUCat.Cells.out (cornerStart f s) (cornerGen f s)

theorem squareTo_gen (w : (square f s).cat.carrier) (hw : (square f s).gen w) :
    cornerGen f s ((squareTo f s).toFun w) := by
  rcases hw with ⟨a, -, -⟩ | ⟨n, σ, g, hg, h, rfl⟩
  · exact (NUCat.nothing_elim a).elim
  · exact Eq.mpr (congrArg (cornerGen f s) (NUCat.Cells.out_cell σ hg h)) hg

/-- The two sides of the square. -/
noncomputable def squareFst : square f s ⟶ Y where
  functor := (squareTo f s).comp (NUCat.pbFst (C := Y.cat) (E := X.cat) f.functor s.functor)
  map_gen w hw := (squareTo_gen f s w hw).1

noncomputable def squareSnd : square f s ⟶ X where
  functor := (squareTo f s).comp (NUCat.pbSnd (C := Y.cat) (E := X.cat) f.functor s.functor)
  map_gen w hw := (squareTo_gen f s w hw).2

theorem square_comm : squareFst f s ≫ f = squareSnd f s ≫ s :=
  hom_ext (congrArg (fun k => (squareTo f s).comp k)
    (NUCat.pb_square (C := Y.cat) (E := X.cat) (B := Z.cat) f.functor s.functor))

variable {s}

/-- **The new side is an acyclic fibration.** -/
theorem AcyclicFib.squareFst (hs : AcyclicFib s) : AcyclicFib (squareFst f s) := by
  refine AcyclicFib.of_lift fun L M i hi a g sq => ?_
  -- first the map to `X`
  have h₀ : (a ≫ squareSnd f s) ≫ s = i ≫ g ≫ f := by
    rw [Category.assoc, ← square_comm, ← Category.assoc, sq, Category.assoc]
  obtain ⟨l, hl, hl'⟩ := hs.exists_lift hi h₀
  -- then the functor to the pullback
  let pair : NUCat.Hom M.cat (corner f s) :=
    NUCat.pbLift (C := Y.cat) (E := X.cat) g.functor l.functor (congrArg Hom.functor hl'.symm)
  have h₁ : NUCat.Hom.comp i.functor pair = NUCat.Hom.comp a.functor (squareTo f s) :=
    NUCat.pb_hom_ext (C := Y.cat) (E := X.cat) (congrArg Hom.functor sq.symm)
      (congrArg Hom.functor hl)
  -- then the map to the new corner
  obtain ⟨K, k₁, k₂, k₃⟩ := L.isPoly.exists_lift M.isPoly i.functor i.map_gen hi (squareTo f s)
    a.functor pair h₁ (fun _ e => (square f s).gen e) fun x hx _ n σ hσ =>
      have hg : cornerGen f s (pair.toFun x) := ⟨g.map_gen x hx, l.map_gen x hx⟩
      ⟨NUCat.Cells.cell n σ (pair.toFun x) hg hσ, NUCat.Cells.cell_fills σ hg hσ,
        NUCat.Cells.out_cell σ hg hσ, NUCat.Cells.gen_cell _ σ hg hσ⟩
  have gens (x : M.cat.carrier) (hx : M.gen x) : (square f s).gen (K.toFun x) := by
    by_cases old : ∃ y, L.gen y ∧ i.functor.toFun y = x
    · obtain ⟨y, hy, rfl⟩ := old
      exact Eq.mpr (congrArg (square f s).gen (congrFun (congrArg NUCat.Hom.toFun k₁) y))
        (a.map_gen y hy)
    · exact k₃ x hx fun y hy e => old ⟨y, hy, e⟩
  exact ⟨⟨K, gens⟩, hom_ext k₁, hom_ext (congrArg
    (fun q => NUCat.Hom.comp q (NUCat.pbFst (C := Y.cat) (E := X.cat) f.functor s.functor)) k₂)⟩

/-- **Squares can be completed**, with an acyclic fibration opposite to the given one. -/
theorem AcyclicFib.exists_square (hs : AcyclicFib s) :
    ∃ (W : Polygraph.{u}) (p : W ⟶ Y) (q : W ⟶ X), AcyclicFib p ∧ p ≫ f = q ≫ s :=
  ⟨square f s, Polygraph.squareFst f s, squareSnd f s, hs.squareFst f, square_comm f s⟩

/-- The same between fibrant polygraphs: the condition for roofs. -/
theorem acyclicFib_pull : HasPull acyclicFib.{u} := fun {X _ _} f p hp => by
  obtain ⟨W, r, q, hr, e⟩ := AcyclicFib.exists_square f.hom hp
  exact ⟨⟨W, hr.fibrant X.property⟩, ObjectProperty.homMk r, ObjectProperty.homMk q, hr,
    ObjectProperty.hom_ext _ e⟩

end Polygraph

end HenryConjecture641.Lib
