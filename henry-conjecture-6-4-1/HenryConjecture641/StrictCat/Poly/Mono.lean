/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.Poly.Extend
public import HenryConjecture641.StrictCat.Poly.Junk
public import HenryConjecture641.StrictCat.Poly.PolyCat
public import HenryConjecture641.StrictCat.Poly.Replace

/-!
# Monomorphisms of polygraphs are the maps that are injective on generators

For maps of polygraphs without identities the following are equivalent (`Polygraph.mono_iff`): to be
a monomorphism, and to be injective on generators. Such a map is even injective on all arrows
(`Polygraph.Cofibration.injective`). For polygraphs in categories with identities this is due to M.
Makkai, *The word problem for computads*, section 5, (9)(ii); S. Henry, arXiv:1711.00744v2, 1.2.5,
quotes it.

*Injective on generators gives injective on all arrows.* The free category on `L` lies in a category
`J` in which every sphere has a filler (`NUCat.exists_junk`). So the inclusion of `L` in `J` extends
along a map `i : L ⟶ M` that is injective on generators: a generator of `M` that does not come from
`L` goes to any filler of its ends. Hence `i` is injective.

*A monomorphism is injective on generators.* Suppose that `i` takes the generators `x` and `y` of
dimension `n` to the same arrow `g`, and that it is injective on the generators below `n`. Then it
is injective on all arrows below `n`, so `x` and `y` have the same ends. Add to the arrows of `L`
below `n` a cell over `g` for all possible ends. This is a polygraph (`Polygraph.oneCell`). It has
two maps to `L`, one takes the new cells to `x` and the other to `y` (`Polygraph.cellMap`), and
after `i` they are equal. So they are equal, and `x = y`.
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory

namespace HenryConjecture641.Lib

universe u

/-! ## Injective on generators gives injective on all arrows -/

namespace NUCat

variable {L M W : NUCat.{u}} {genL : L.carrier → Prop} {genM : M.carrier → Prop}

/-- If every sphere of `W` has a filler, then functors to `W` extend along each map of polygraphs
that is injective on generators. -/
theorem IsPolygraph.exists_extension (hL : IsPolygraph L genL) (hM : IsPolygraph M genM)
    (i : Hom L M) (hi : ∀ l, genL l → genM (i.toFun l))
    (inj : ∀ l l', genL l → genL l' → i.toFun l = i.toFun l' → l = l')
    (fill : ∀ n (σ : W.Sphere n), ∃ e, W.Fills n σ e) (h : Hom L W) :
    ∃ F : Hom M W, i.comp F = h := by
  obtain ⟨F, hF, -, -⟩ := hL.exists_lift hM i hi inj (toTerminal W) h (toTerminal M)
    (terminal_hom_ext _ _) (fun _ _ => True) (by
      intro x _ _ n σ hσ
      obtain ⟨e, he⟩ := fill n σ
      exact ⟨e, he, terminal_ext (((toTerminal W).dim_map e).trans
        ((dim_eq_iff.2 he.hasDim).trans (dim_eq_iff.2 hσ.hasDim).symm)), trivial⟩)
  exact ⟨F, hF⟩

/-- **A map of polygraphs that is injective on generators is injective on all arrows.** -/
theorem IsPolygraph.injective (hL : IsPolygraph L genL) (hM : IsPolygraph M genM) (i : Hom L M)
    (hi : ∀ l, genL l → genM (i.toFun l))
    (inj : ∀ l l', genL l → genL l' → i.toFun l = i.toFun l' → l = l') {x y : L.carrier}
    (e : i.toFun x = i.toFun y) : x = y := by
  obtain ⟨J, j, hj, fill⟩ := exists_junk L
  obtain ⟨F, hF⟩ := hL.exists_extension hM i hi inj fill j
  have h (z : L.carrier) : F.toFun (i.toFun z) = j.toFun z := congrFun (congrArg Hom.toFun hF) z
  exact hj x y ((h x).symm.trans ((congrArg F.toFun e).trans (h y)))

/-- If a functor is injective on the arrows below `n`, then an arrow of dimension `n` has the ends
that its image has. -/
theorem fills_of_map {i : Hom L M} {n : Nat}
    (inj : ∀ a b, L.dim a < n → L.dim b < n → i.toFun a = i.toFun b → a = b) {z : L.carrier}
    (hz : L.dim z = n) {m : Nat} {σ : L.Sphere m} (h : M.Fills m (σ.map i) (i.toFun z)) :
    L.Fills m σ z := by
  have hm : L.dim z = m := (i.dim_map z).symm.trans (dim_eq_iff.2 h.hasDim)
  cases m with
  | zero => exact dim_eq_iff.1 hm
  | succ m =>
    have low {a : L.carrier} (ha : L.dim a ≤ m) : L.dim a < n :=
      Nat.lt_of_le_of_lt ha (Nat.lt_of_succ_le (Nat.le_of_eq (hm.symm.trans hz)))
    have hb (e : Bool) : L.dim (L.str.bd e m z) ≤ m :=
      Nat.le_trans (Nat.le_of_eq (L.dim_bd e m z)) (Nat.min_le_left _ _)
    exact ⟨dim_eq_iff.1 hm,
      inj _ _ (low (hb false)) (low (Nat.le_of_eq (dim_eq_iff.2 σ.2.1)))
        ((i.map_src m z).trans h.2.1),
      inj _ _ (low (hb true)) (low (Nat.le_of_eq (dim_eq_iff.2 σ.2.2.1)))
        ((i.map_tgt m z).trans h.2.2)⟩

end NUCat

namespace Polygraph

variable {L M : Polygraph.{u}} {i : L ⟶ M}

/-- **A map that is injective on generators is injective on all arrows.** -/
theorem Cofibration.injective (hi : Cofibration i) {x y : L.cat.carrier}
    (e : i.functor.toFun x = i.functor.toFun y) : x = y :=
  L.isPoly.injective M.isPoly i.functor i.map_gen hi e

/-- **A map that is injective on generators is a monomorphism.** -/
theorem Cofibration.mono (hi : Cofibration i) : Mono i where
  right_cancellation {K} f g h := by
    have h' : (f ≫ i).functor = (g ≫ i).functor := by rw [h]
    exact hom_ext (K.isPoly.hom_ext fun z hz => hi _ _ (f.map_gen z hz) (g.map_gen z hz)
      (congrFun (congrArg NUCat.Hom.toFun h') z))

/-! ## Two maps that are equal after `i` -/

section Twins

variable (i) (n : Nat) (g : M.cat.carrier)

/-- The arrows of `L` below `n`, and a cell over the arrow `g` of `M` for all possible ends. -/
noncomputable def oneCell : Polygraph.{u} where
  cat := NUCat.Cells.cat ((L.cat.belowι n).comp i.functor) fun g' => g' = g
  gen := NUCat.Cells.Gen ((L.cat.belowι n).comp i.functor) (fun g' => g' = g) fun a => L.gen a.1
  isPoly := NUCat.Cells.isPolygraph (L.isPoly.below n)

variable {n g}
  (inj : ∀ a b, L.cat.dim a < n → L.cat.dim b < n →
    i.functor.toFun a = i.functor.toFun b → a = b)
  {z : L.cat.carrier} (hz : L.cat.dim z = n) (hg : i.functor.toFun z = g)

/-- An arrow `z` over `g` can serve as the cell over `g` for all possible ends. -/
def cellTest : NUCat.Cells.Test ((L.cat.belowι n).comp i.functor) fun g' => g' = g where
  D := L.cat
  inn := L.cat.belowι n
  out := i.functor
  comm := rfl
  fill _ _ _ _ _ := z
  fills _ _ _ hg' h := NUCat.fills_of_map inj hz (by
    rw [hg, ← hg']
    exact h)
  out_fill _ _ _ hg' _ := hg.trans hg'.symm

/-- The map from `oneCell` to `L` that takes the new cells to the generator `z`. -/
noncomputable def cellMap (gz : L.gen z) : oneCell i n g ⟶ L where
  functor := NUCat.Cells.ev (cellTest i inj hz hg)
  map_gen := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨m, σ, g', hg', h, rfl⟩)
    · exact Eq.mpr (congrArg L.gen (NUCat.Cells.ev_inn (cellTest i inj hz hg) a)) ha
    · exact Eq.mpr (congrArg L.gen (NUCat.Cells.ev_cell (cellTest i inj hz hg) σ hg' h)) gz

/-- After `i` it does not depend on `z`. -/
theorem cellMap_comp (gz : L.gen z) : (cellMap i inj hz hg gz ≫ i).functor =
    NUCat.Cells.out ((L.cat.belowι n).comp i.functor) fun g' => g' = g :=
  NUCat.Cells.ev_comp_out (cellTest i inj hz hg)

include inj hz hg in
/-- A monomorphism that is injective below `n` does not identify generators of dimension `n`. -/
theorem eq_of_mono [Mono i] (gz : L.gen z) {z' : L.cat.carrier} (hz' : L.cat.dim z' = n)
    (hg' : i.functor.toFun z' = g) (gz' : L.gen z') : z = z' := by
  have e : cellMap i inj hz hg gz = cellMap i inj hz' hg' gz' :=
    (cancel_mono i).1 (hom_ext ((cellMap_comp i inj hz hg gz).trans
      (cellMap_comp i inj hz' hg' gz').symm))
  have e' : (cellMap i inj hz hg gz).functor = (cellMap i inj hz' hg' gz').functor := by rw [e]
  -- the ends of `z` give one of the new cells
  obtain ⟨τ, hτ, -⟩ := NUCat.exists_lowSphere hz
  have h : M.cat.Fills n ((τ.map (NUCat.Cells.inn ((L.cat.belowι n).comp i.functor)
      fun g' => g' = g)).map (NUCat.Cells.out _ _)) g := by
    rw [← NUCat.Sphere.map_comp, NUCat.Cells.inn_comp_out, NUCat.Sphere.map_comp, ← hg]
    exact hτ.map i.functor
  exact (NUCat.Cells.ev_cell (cellTest i inj hz hg) _ rfl h).symm.trans
    ((congrFun (congrArg NUCat.Hom.toFun e') _).trans
      (NUCat.Cells.ev_cell (cellTest i inj hz' hg') _ rfl h))

end Twins

/-- **A monomorphism is injective on generators.** -/
theorem cofibration_of_mono (i : L ⟶ M) [Mono i] : Cofibration i := by
  have key (n : Nat) : ∀ x y, L.gen x → L.gen y → L.cat.dim x = n →
      i.functor.toFun x = i.functor.toFun y → x = y := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x y hx hy hd e
      have hd' : L.cat.dim y = n := (i.functor.dim_map y).symm.trans
        ((congrArg M.cat.dim e).symm.trans ((i.functor.dim_map x).trans hd))
      refine eq_of_mono i (fun a b ha hb h => ?_) hd e hx hd' rfl hy
      have h' := (L.isPoly.below n).injective (M.isPoly.below n) (NUCat.Hom.below i.functor n)
        (fun l hl => i.map_gen l.1 hl)
        (fun l l' hl hl' h'' => Subtype.ext
          (ih _ l.2 l.1 l'.1 hl hl' rfl (congrArg Subtype.val h'')))
        (x := ⟨a, ha⟩) (y := ⟨b, hb⟩) (Subtype.ext h)
      exact congrArg Subtype.val h'
  exact fun x y hx hy e => key _ x y hx hy rfl e

/-- **The monomorphisms of polygraphs are the maps that are injective on generators.** -/
theorem mono_iff : Mono i ↔ Cofibration i :=
  ⟨fun _ => cofibration_of_mono i, fun h => h.mono⟩

end Polygraph

end HenryConjecture641.Lib
