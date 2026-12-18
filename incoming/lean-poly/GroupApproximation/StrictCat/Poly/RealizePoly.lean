import GroupApproximation.StrictCat.Poly.PolyNerve
import GroupApproximation.StrictCat.Poly.Realize

/-!
# The inclusion of semi-simplicial sets into polygraphs

* `SSSet.isPolygraph_real`: the category that a semi-simplicial set `X` generates is a polygraph,
  with the cells of the simplices as generators.
* `Polygraph.nerve_isRightAdjoint`: the nerve of polygraphs `Y ↦ Hom(O_n, Y)` has a left adjoint.
  This left adjoint is the inclusion of semi-simplicial sets into polygraphs of which S. Henry
  speaks in arXiv:1807.02627, 6.3.4 and Conjecture 6.4.1: it commutes with colimits and takes the
  simplex to the oriental.

*Why it is a polygraph.* Let `F` be a functor to `E` on the arrows of `real X` below `n`, with
values for the generators of dimension `n`. The oriental is a polygraph, so for each simplex the
functor on the oriental extends to the arrows below `n + 1`, in one way only, and therefore
compatibly with the faces. These extensions are a map from `X` to the nerve of the category of pairs
of an arrow of `real X` and an arrow of `Ch E (n + 1)` with the same image in `Ch E n`. The functor
that belongs to this map has the identity as its first component, and the second one is the
extension.
-/

set_option autoImplicit false

open CategoryTheory Opposite

namespace Simpson

universe u

/-! ## Extensions along a functor of polygraphs -/

namespace NUCat

variable {V K E : NUCat.{u}} {gen : V.carrier → Prop} {genK : K.carrier → Prop} {n : Nat}
  {F : Hom (V.below n) E}

/-- The given values, on the generators of `K`. -/
noncomputable def GenValues.pull (φ : GenValues V gen F) (t : Hom K V)
    (ht : ∀ a, genK a → gen (t.toFun a)) : GenValues K genK ((t.below n).comp F) where
  val a ha hd := φ.val (t.toFun a) (ht a ha) ((t.dim_map a).trans hd)
  dim_val a ha hd := φ.dim_val (t.toFun a) (ht a ha) ((t.dim_map a).trans hd)
  bd_val a ha hd e j hj :=
    (φ.bd_val (t.toFun a) (ht a ha) ((t.dim_map a).trans hd) e j hj).trans
      (congrArg F.toFun (Subtype.ext (t.map_bd e j a).symm))

/-- An extension on `V` gives one on `K`. -/
theorem Extends.pull {φ : GenValues V gen F} {F' : Hom (V.below (n + 1)) E} (h : Extends F φ F')
    (t : Hom K V) (ht : ∀ a, genK a → gen (t.toFun a)) :
    Extends ((t.below n).comp F) (φ.pull t ht) ((t.below (n + 1)).comp F') where
  old a ha := h.old (t.toFun a) (Nat.lt_of_le_of_lt (Nat.le_of_eq (t.dim_map a)) ha)
  gens a ha hd := h.gens (t.toFun a) (ht a ha) ((t.dim_map a).trans hd)

/-- Extensions on a polygraph along equal functors are equal. -/
theorem Extends.pull_unique (hK : IsPolygraph K genK) {φ : GenValues V gen F} {t t' : Hom K V}
    (e : t = t') {ht : ∀ a, genK a → gen (t.toFun a)} {ht' : ∀ a, genK a → gen (t'.toFun a)}
    {A B : Hom (K.below (n + 1)) E} (hA : Extends ((t.below n).comp F) (φ.pull t ht) A)
    (hB : Extends ((t'.below n).comp F) (φ.pull t' ht') B) : A = B := by
  subst e
  obtain ⟨_, -, u⟩ := hK n E _ (φ.pull t ht)
  exact (u A hA).trans (u B hB).symm

/-- The square that belongs to an extension on `K`. -/
theorem Extends.square {φ : GenValues V gen F} {t : Hom K V}
    {ht : ∀ a, genK a → gen (t.toFun a)} {A : Hom (K.below (n + 1)) E}
    (hA : Extends ((t.below n).comp F) (φ.pull t ht) A) :
    t.comp F.toCh = A.toCh.comp (res E n) := ch_hom_ext fun a ha => by
  have ha' : V.dim (t.toFun a) < n := Nat.lt_of_le_of_lt (Nat.le_of_eq (t.dim_map a)) ha
  exact (toCh_of_lt F ha').trans ((congrArg (intoCh E n).toFun (hA.old a ha)).symm.trans
    ((res_intoCh _).symm.trans
      (congrArg (res E n).toFun (toCh_of_lt A (Nat.lt_succ_of_lt ha))).symm))

/-- A functor to `Ch E (n + 1)` that lies over `F` and has the given values at the generators of
dimension `n` gives an extension. -/
theorem exists_extends_of_ch (φ : GenValues V gen F) (H : Hom V (Ch E (n + 1)))
    (hH : H.comp (res E n) = F.toCh)
    (hg : ∀ x hx hd, H.toFun x = (intoCh E (n + 1)).toFun (φ.val x hx hd)) :
    ∃ F', Extends F φ F' := by
  obtain ⟨F', hF'⟩ := exists_toCh H
  have val (x : V.carrier) (hx : V.dim x < n + 1) :
      (intoCh E (n + 1)).toFun (F'.toFun ⟨x, hx⟩) = H.toFun x :=
    (toCh_of_lt F' hx).symm.trans (congrFun (congrArg Hom.toFun hF') x)
  have dF' (x : V.carrier) (hx : V.dim x < n + 1) : E.dim (F'.toFun ⟨x, hx⟩) = V.dim x :=
    (F'.dim_map _).trans (below_dim _ _)
  refine ⟨F', fun x hx => ?_, fun x hx hd => ?_⟩
  · have h₁ : (intoCh E n).toFun (F'.toFun ⟨x, Nat.lt_succ_of_lt hx⟩) =
        (intoCh E n).toFun (F.toFun ⟨x, hx⟩) :=
      (res_intoCh _).symm.trans ((congrArg (res E n).toFun (val x (Nat.lt_succ_of_lt hx))).trans
        ((congrFun (congrArg Hom.toFun hH) x).trans (toCh_of_lt F hx)))
    have h₂ := dF' x (Nat.lt_succ_of_lt hx)
    have h₃ : E.dim (F.toFun ⟨x, hx⟩) = V.dim x := (F.dim_map _).trans (below_dim _ _)
    exact intoCh_injective (by omega) (by omega) h₁
  · have hx' : V.dim x < n + 1 := Nat.lt_succ_of_le (Nat.le_of_eq hd)
    have h₂ := dF' x hx'
    have h₃ := φ.dim_val x hx hd
    exact intoCh_injective (n := n + 1) (by omega) (by omega) ((val x hx').trans (hg x hx hd))

end NUCat

/-! ## The category of a semi-simplicial set is a polygraph -/

namespace SSSet

variable (X : SSSet)

/-- The generators of `real X` are the cells of the simplices. -/
def RealGen (v : (real X).carrier) : Prop :=
  ∃ (k : SemiSimplexCategory) (x : X.obj (op k)), realCell x = v

variable {X}

/-- The generators of the oriental: the atoms. -/
abbrev OrGen (n : ℕ) : (oriental n).carrier → Prop := DirCx.IsGen (DirCx.simplex_good n)

theorem orGen_top (n : ℕ) : OrGen n (topAtom n) := ⟨DirCx.whole n, rfl⟩

theorem orGen_map {k l : SemiSimplexCategory} (β : l ⟶ k) (a : (oriental l.len).carrier)
    (ha : OrGen l.len a) :
    OrGen k.len ((orientalMap (SemiSimplexCategory.homEquiv β)).toFun a) := by
  obtain ⟨b, rfl⟩ := ha
  exact ⟨(incl β).toFun b,
    ((incl β).functor_atom (DirCx.simplex_good l.len) (DirCx.simplex_good k.len) b).symm⟩

theorem toReal_gen {k : SemiSimplexCategory} (x : X.obj (op k)) (a : (oriental k.len).carrier)
    (ha : OrGen k.len a) : RealGen X ((toReal x).toFun a) := by
  obtain ⟨b, rfl⟩ := ha
  obtain ⟨l, β, hβ⟩ := exists_face b
  exact ⟨l, X.map β.op x, (toReal_atom β x hβ).symm⟩

section Extension

variable {E : NUCat.{0}} {n : ℕ} {F : NUCat.Hom ((real X).below n) E}
  (φ : NUCat.GenValues (real X) (RealGen X) F)

/-- The extension on the oriental of a simplex. -/
theorem exists_part {k : SemiSimplexCategory} (x : X.obj (op k)) :
    ∃ A : NUCat.Hom ((oriental k.len).below (n + 1)) E,
      NUCat.Extends ((NUCat.Hom.below (toReal x) n).comp F) (φ.pull (toReal x) (toReal_gen x)) A :=
  let ⟨A, hA, _⟩ := DirCx.isPolygraph_nu (DirCx.simplex_good k.len) n E _
    (φ.pull (toReal x) (toReal_gen x))
  ⟨A, hA⟩

/-- A choice of it; there is only one. -/
noncomputable def part' {k : SemiSimplexCategory} (x : X.obj (op k)) :
    NUCat.Hom ((oriental k.len).below (n + 1)) E := (exists_part φ x).choose

theorem part'_extends {k : SemiSimplexCategory} (x : X.obj (op k)) :
    NUCat.Extends ((NUCat.Hom.below (toReal x) n).comp F) (φ.pull (toReal x) (toReal_gen x))
      (part' φ x) := (exists_part φ x).choose_spec

/-- The extensions are compatible with the faces. -/
theorem part'_map {k l : SemiSimplexCategory} (β : l ⟶ k) (x : X.obj (op k)) :
    part' φ (X.map β.op x) = (NUCat.Hom.below
      (orientalMap (SemiSimplexCategory.homEquiv β)) (n + 1)).comp (part' φ x) :=
  NUCat.Extends.pull_unique (DirCx.isPolygraph_nu (DirCx.simplex_good l.len))
    (toReal_map β x) (ht := toReal_gen (X.map β.op x))
    (ht' := fun a ha => toReal_gen x _ (orGen_map β a ha)) (part'_extends φ (X.map β.op x))
    ((part'_extends φ x).pull (orientalMap (SemiSimplexCategory.homEquiv β)) (orGen_map β))

/-- Pairs of an arrow of `real X` and an arrow of `Ch E (n + 1)` with the same image. -/
noncomputable abbrev Pairs (F : NUCat.Hom ((real X).below n) E) : NUCat.{0} :=
  NUCat.pb F.toCh (NUCat.res E n)

/-- The pair that belongs to a simplex. -/
noncomputable def pairAt {k : SemiSimplexCategory} (x : X.obj (op k)) :
    oriental k.len ⟶ Pairs F :=
  NUCat.pbLift (toReal x) (part' φ x).toCh (part'_extends φ x).square

theorem pairAt_map {k l : SemiSimplexCategory} (β : l ⟶ k) (x : X.obj (op k)) :
    pairAt φ (X.map β.op x) =
      orientalMap (SemiSimplexCategory.homEquiv β) ≫ pairAt φ x := by
  refine NUCat.pb_hom_ext (toReal_map β x) ?_
  have h₁ : (part' φ (X.map β.op x)).toCh = ((NUCat.Hom.below
      (orientalMap (SemiSimplexCategory.homEquiv β)) (n + 1)).comp (part' φ x)).toCh :=
    congrArg (fun A : NUCat.Hom ((oriental l.len).below (n + 1)) E => A.toCh) (part'_map φ β x)
  exact h₁.trans (NUCat.toCh_comp (orientalMap (SemiSimplexCategory.homEquiv β)) (part' φ x))

/-- The functor to the pairs. -/
noncomputable def toPairs : real X ⟶ Pairs F :=
  desc (nerveMk (fun _ x => pairAt φ x) fun _ _ β x => pairAt_map φ β x)

theorem toReal_toPairs {k : SemiSimplexCategory} (x : X.obj (op k)) :
    toReal x ≫ toPairs φ = pairAt φ x :=
  toReal_comp_desc (nerveMk (fun _ x => pairAt φ x) fun _ _ β x => pairAt_map φ β x) x

/-- The first component is the identity. -/
theorem toPairs_fst : NUCat.Hom.comp (toPairs φ) (NUCat.pbFst F.toCh (NUCat.res E n)) =
    NUCat.Hom.id (real X) :=
  real_hom_ext fun _ x => congrArg
    (fun f : oriental _ ⟶ Pairs F => NUCat.Hom.comp f (NUCat.pbFst F.toCh (NUCat.res E n)))
    (toReal_toPairs φ x)

/-- The second component. -/
noncomputable def toChSucc : NUCat.Hom (real X) (NUCat.Ch E (n + 1)) :=
  NUCat.Hom.comp (toPairs φ) (NUCat.pbSnd F.toCh (NUCat.res E n))

theorem toChSucc_res : (toChSucc φ).comp (NUCat.res E n) = F.toCh :=
  (congrArg (fun f : NUCat.Hom (Pairs F) (NUCat.Ch E n) => NUCat.Hom.comp (toPairs φ) f)
    (NUCat.pb_square F.toCh (NUCat.res E n))).symm.trans
    (congrArg (fun f : NUCat.Hom (real X) (real X) => f.comp F.toCh) (toPairs_fst φ))

theorem toReal_toChSucc {k : SemiSimplexCategory} (x : X.obj (op k))
    (a : (oriental k.len).carrier) :
    (toChSucc φ).toFun ((toReal x).toFun a) = (part' φ x).toCh.toFun a :=
  congrArg (fun f : oriental k.len ⟶ Pairs F =>
    (NUCat.pbSnd F.toCh (NUCat.res E n)).toFun (NUCat.Hom.toFun f a)) (toReal_toPairs φ x)

theorem toChSucc_gen (v : (real X).carrier) (hv : RealGen X v) (hd : (real X).dim v = n) :
    (toChSucc φ).toFun v = (NUCat.intoCh E (n + 1)).toFun (φ.val v hv hd) := by
  obtain ⟨k, x, rfl⟩ := hv
  have t := toReal_top x
  have d : (oriental k.len).dim (topAtom k.len) = n :=
    (NUCat.Hom.dim_map (toReal x) (topAtom k.len)).symm.trans ((congrArg (real X).dim t).trans hd)
  have h₁ := (part'_extends φ x).gens (topAtom k.len) (orGen_top k.len) d
  exact (congrArg (toChSucc φ).toFun t).symm.trans ((toReal_toChSucc φ x (topAtom k.len)).trans
    ((NUCat.toCh_of_lt (part' φ x) (Nat.lt_succ_of_le (Nat.le_of_eq d))).trans
      (congrArg (NUCat.intoCh E (n + 1)).toFun (h₁.trans (φ.congr t _ _ _ _)))))

end Extension

variable (X) in
/-- **The category that a semi-simplicial set generates is a polygraph**; the generators are the
cells of the simplices. -/
theorem isPolygraph_real : NUCat.IsPolygraph (real X) (RealGen X) := by
  intro n E F φ
  obtain ⟨F', hF'⟩ := NUCat.exists_extends_of_ch φ (toChSucc φ) (toChSucc_res φ) (toChSucc_gen φ)
  refine ⟨F', hF', fun F'' hF'' => NUCat.toCh_injective (real_hom_ext fun k x => ?_)⟩
  -- two extensions agree on the oriental of each simplex
  have e : (NUCat.Hom.below (toReal x) (n + 1)).comp F'' =
      (NUCat.Hom.below (toReal x) (n + 1)).comp F' :=
    NUCat.Extends.pull_unique (DirCx.isPolygraph_nu (DirCx.simplex_good k.len)) rfl
      (hF''.pull (toReal x) (toReal_gen x)) (hF'.pull (toReal x) (toReal_gen x))
  exact (NUCat.toCh_comp (toReal x) F'').symm.trans
    ((congrArg (fun A : NUCat.Hom ((oriental k.len).below (n + 1)) E => A.toCh) e).trans
      (NUCat.toCh_comp (toReal x) F'))

end SSSet

/-! ## The left adjoint of the nerve -/

namespace Polygraph

open SSSet

/-- The polygraph with one generator for each simplex. -/
noncomputable def ofSSSet (X : SSSet) : Polygraph.{0} := ⟨real X, RealGen X, isPolygraph_real X⟩

variable {X : SSSet} {Y : Polygraph.{0}}

/-- The map of polygraphs from the oriental that belongs to a simplex. -/
noncomputable def simplexMap {k : SemiSimplexCategory} (x : X.obj (op k)) :
    orientals.obj k ⟶ ofSSSet X :=
  (⟨toReal x, toReal_gen x⟩ : Polygraph.Hom (orientals.obj k) (ofSSSet X))

/-- The map from `X` to the nerve of its polygraph. -/
noncomputable def unitOf (X : SSSet) : X ⟶ nerve.obj (ofSSSet X) :=
  homMk (fun _ x => simplexMap x) fun _ _ β _ x => hom_ext (toReal_map β x)

theorem unitOf_app {k : SemiSimplexCategory} (x : X.obj (op k)) :
    (show orientals.obj k ⟶ ofSSSet X from (unitOf X).app (op k) x) = simplexMap x := rfl

/-- A map to the nerve of a polygraph, for a simplex. -/
def polyValue (φ : X ⟶ nerve.obj Y) {k : SemiSimplexCategory} (x : X.obj (op k)) :
    orientals.obj k ⟶ Y := φ.app (op k) x

theorem value_toNerve (φ : X ⟶ nerve.obj Y) {k : SemiSimplexCategory} (x : X.obj (op k)) :
    value (φ ≫ toNerve Y) x = (polyValue φ x).functor := rfl

/-- The map of polygraphs that belongs to a map to the nerve. -/
noncomputable def polyDesc (φ : X ⟶ nerve.obj Y) : ofSSSet X ⟶ Y :=
  (⟨desc (φ ≫ toNerve Y), by
    rintro v ⟨k, x, rfl⟩
    have h := (polyValue φ x).map_gen (topAtom k.len) (orGen_top k.len)
    have e := desc_realCell (φ ≫ toNerve Y) x
    exact Eq.mp (congrArg Y.gen e.symm) h⟩ : Polygraph.Hom (ofSSSet X) Y)

theorem unitOf_polyDesc (φ : X ⟶ nerve.obj Y) : unitOf X ≫ nerve.map (polyDesc φ) = φ :=
  NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x =>
    hom_ext (toReal_comp_desc (φ ≫ toNerve Y) (k := k.unop) x))

theorem ofSSSet_hom_ext {f g : ofSSSet X ⟶ Y}
    (h : unitOf X ≫ nerve.map f = unitOf X ≫ nerve.map g) : f = g :=
  hom_ext (real_hom_ext fun k x => by
    have e : polyValue (unitOf X ≫ nerve.map f) x = polyValue (unitOf X ≫ nerve.map g) x :=
      congrArg (fun φ : X ⟶ nerve.obj Y => polyValue φ x) h
    exact congrArg (fun m : orientals.obj k ⟶ Y => m.functor) e)

/-- Maps from the polygraph of `X` to `Y` are maps from `X` to the nerve of `Y`. -/
noncomputable def homEquivNerve (X : SSSet) (Y : Polygraph.{0}) :
    (ofSSSet X ⟶ Y) ≃ (X ⟶ nerve.obj Y) where
  toFun f := unitOf X ≫ nerve.map f
  invFun φ := polyDesc φ
  left_inv f := ofSSSet_hom_ext (unitOf_polyDesc (unitOf X ≫ nerve.map f))
  right_inv φ := unitOf_polyDesc φ

theorem homEquivNerve_comp (X : SSSet) (Y Z : Polygraph.{0}) (g : Y ⟶ Z) (h : ofSSSet X ⟶ Y) :
    homEquivNerve X Z (h ≫ g) = homEquivNerve X Y h ≫ nerve.map g :=
  (congrArg (fun m : nerve.obj (ofSSSet X) ⟶ nerve.obj Z => unitOf X ≫ m)
    (nerve.map_comp h g)).trans (Category.assoc _ _ _).symm

/-- **The inclusion of semi-simplicial sets into polygraphs** that the orientals induce. -/
noncomputable def inclusion : SSSet ⥤ Polygraph.{0} :=
  Adjunction.leftAdjointOfEquiv homEquivNerve homEquivNerve_comp

/-- It is the left adjoint of the nerve. -/
noncomputable def inclusionAdj : inclusion ⊣ nerve :=
  Adjunction.adjunctionOfEquivLeft homEquivNerve homEquivNerve_comp

/-- **The nerve of polygraphs has a left adjoint.** -/
theorem nerve_isRightAdjoint : nerve.IsRightAdjoint := inclusionAdj.isRightAdjoint

end Polygraph

end Simpson
