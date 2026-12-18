/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.SemiSimplicial.Lifting
public import HenryConjecture641.StrictCat.Poly.AtomsFree
public import HenryConjecture641.StrictCat.Poly.PolyCat
public import HenryConjecture641.StrictCat.Statement

/-!
# The orientals as polygraphs, and the nerve of a polygraph

* `DirCx.isPolygraph_nu`: for a complex `K` with a unital, strongly loop-free basis the category
  `νK` is a polygraph, and the atoms are its generators (R. Steiner, arXiv:math/0403237, Theorem
  6.1).
* `Polygraph.nu`, `Polygraph.nuMap`: `νK` as an object of the category of polygraphs, and the map
  that belongs to an inclusion of complexes. It is injective on generators.
* `Polygraph.orientals`: the orientals with the face maps, as polygraphs. S. Henry,
  arXiv:1807.02627, 6.4.1, speaks of the functor from semi-simplicial sets to polygraphs that they
  induce.
* `Polygraph.nerve`: the functor `X ↦ Hom(O_n, X)`, maps of polygraphs. It is the right adjoint of
  the functor just named; that is not proved here.
* `Polygraph.toNerve X`: the map from the nerve of the polygraph `X` to the nerve of its free
  category. It forgets that a functor takes generators to generators, and it is natural in `X`.
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory Opposite

namespace HenryConjecture641.Lib

/-! ## The category of a complex is a polygraph -/

namespace DirCx

variable {K : DirCx}

/-- The atoms, as generators of `νK`. -/
def IsGen (hK : K.Good) (x : (K.nu hK).carrier) : Prop := ∃ b, atom hK b = x

/-- **`νK` is a polygraph with the atoms as generators.** -/
theorem isPolygraph_nu (hK : K.Good) : NUCat.IsPolygraph (K.nu hK) (IsGen hK) := by
  intro n E F φ
  obtain ⟨G, ⟨h₁, h₂⟩, hu⟩ := existsUnique_below hK n F
    (fun b h => φ.val (atom hK b) ⟨b, rfl⟩ ((dim_atom hK b).trans h))
    (fun _ _ => NUCat.dim_eq_iff.1 (φ.dim_val _ _ _))
    fun b h e m _ hm hy =>
      (φ.bd_val (atom hK b) ⟨b, rfl⟩ ((dim_atom hK b).trans h) e m (by omega)).trans
        (congrArg F.toFun (Subtype.ext hy.symm))
  refine ⟨G, ⟨fun x hx => h₁ x (Nat.lt_succ_of_lt hx) hx, ?_⟩, fun G' hG' => hu G' ⟨?_, ?_⟩⟩
  · rintro x ⟨b, rfl⟩ hd
    exact h₂ b ((dim_atom hK b).symm.trans hd) (Nat.lt_succ_of_le (Nat.le_of_eq hd))
  · exact fun x _ h' => hG'.old x h'
  · exact fun b h _ => hG'.gens (atom hK b) ⟨b, rfl⟩ ((dim_atom hK b).trans h)

end DirCx

namespace Polygraph

variable {K L M : DirCx}

/-- The category of a complex, as a polygraph. -/
def nu (K : DirCx) (hK : K.Good) : Polygraph.{0} where
  cat := K.nu hK
  gen := DirCx.IsGen hK
  isPoly := DirCx.isPolygraph_nu hK

/-- The map of polygraphs that belongs to an inclusion of complexes: atoms go to atoms. -/
def nuMap (i : DirCx.Incl K L) (hK : K.Good) (hL : L.Good) : nu K hK ⟶ nu L hL :=
  (⟨i.functor hK hL, by
    rintro x ⟨b, rfl⟩
    exact ⟨i.toFun b, (i.functor_atom hK hL b).symm⟩⟩ : Polygraph.Hom (nu K hK) (nu L hL))

theorem nuMap_functor (i : DirCx.Incl K L) (hK : K.Good) (hL : L.Good) :
    (nuMap i hK hL).functor = i.functor hK hL := rfl

theorem nuMap_refl (hK : K.Good) : nuMap (DirCx.Incl.refl K) hK hK = 𝟙 (nu K hK) :=
  hom_ext (DirCx.Incl.functor_refl hK)

theorem nuMap_trans (i : DirCx.Incl K L) (j : DirCx.Incl L M) (hK : K.Good) (hL : L.Good)
    (hM : M.Good) : nuMap (i.trans j) hK hM = nuMap i hK hL ≫ nuMap j hL hM :=
  hom_ext (DirCx.Incl.functor_trans i j hK hL hM)

/-- An inclusion of complexes gives a map that is injective on generators. -/
theorem nuMap_cofibration (i : DirCx.Incl K L) (hK : K.Good) (hL : L.Good) :
    Cofibration (nuMap i hK hL) := fun _ _ _ _ h => i.push_injective h

/-! ## The orientals -/

/-- The orientals as polygraphs, with the face maps. -/
def orientals : SemiSimplexCategory ⥤ Polygraph.{0} where
  obj n := nu (DirCx.simplex n.len) (DirCx.simplex_good n.len)
  map f := nuMap (DirCx.simplexIncl (SemiSimplexCategory.homEquiv f)) _ _
  map_id n := hom_ext (HenryConjecture641.Lib.orientals.map_id n)
  map_comp f g := hom_ext (HenryConjecture641.Lib.orientals.map_comp f g)

/-- The free category on the polygraph `O_n` is the category `O_n`. -/
theorem orientals_obj_cat (n : SemiSimplexCategory) :
    (orientals.obj n).cat = HenryConjecture641.Lib.orientals.obj n := rfl

theorem orientals_map_functor {n m : SemiSimplexCategory} (f : n ⟶ m) :
    (orientals.map f).functor = HenryConjecture641.Lib.orientals.map f := rfl

/-! ## The nerve -/

/-- The nerve of a polygraph: `n ↦ Hom(O_n, X)`, maps of polygraphs. -/
def nerve : Polygraph.{0} ⥤ SSSet :=
  yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj orientals.op

/-- From the nerve of a polygraph to the nerve of its free category. -/
def toNerve (X : Polygraph.{0}) : nerve.obj X ⟶ streetNerve.obj X.cat :=
  SSSet.homMk
    (fun k (f : orientals.obj k ⟶ X) => (f.functor : HenryConjecture641.Lib.orientals.obj k ⟶ X.cat))
    fun _ _ _ _ _ => rfl

theorem toNerve_app (X : Polygraph.{0}) (k : SemiSimplexCategory) (f : orientals.obj k ⟶ X) :
    ((toNerve X).app (op k) (show (nerve.obj X).obj (op k) from f) :
      HenryConjecture641.Lib.orientals.obj k ⟶ X.cat) = f.functor := rfl

/-- `toNerve` is natural. -/
theorem toNerve_naturality {X Y : Polygraph.{0}} (h : X ⟶ Y) :
    nerve.map h ≫ toNerve Y = toNerve X ≫ streetNerve.map h.functor :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

end Polygraph

end HenryConjecture641.Lib
