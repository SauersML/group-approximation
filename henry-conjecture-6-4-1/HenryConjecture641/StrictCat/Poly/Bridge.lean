/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.Defs
public import HenryConjecture641.StrictCat.Poly.Polygraph

/-!
# The definitions in the statement of the conjecture are those of the library: categories

`Defs.lean` repeats the definitions, so that it can be read alone. Here it is proved that they
are the same as those that the proofs use:

* `NUCat.toLib`, `NUCat.ofLib`: categories without identities;
* `NUCat.Hom.toLib`, `NUCat.Hom.ofLib`: functors;
* `NUCat.HomBelow.toLib`, `NUCat.HomBelow.ofLib`: functors on the arrows below a dimension;
* `NUCat.isPolygraph_toLib_iff`: being free on a set of generators.

Each pair is inverse to each other, by definition.
-/

set_option autoImplicit false

@[expose] public section

namespace HenryConjecture641

universe u

/-! ## Categories -/

/-- The same category in the library. -/
def InfCat.toLib {X : Type u} (C : InfCat X) : Lib.InfCat X where
  src := C.src
  tgt := C.tgt
  comp := C.comp
  exists_dim := C.exists_dim
  src_src_lt := C.src_src_lt
  src_tgt_lt := C.src_tgt_lt
  tgt_src_lt := C.tgt_src_lt
  tgt_tgt_lt := C.tgt_tgt_lt
  src_src_ge := C.src_src_ge
  src_tgt_ge := C.src_tgt_ge
  tgt_src_ge := C.tgt_src_ge
  tgt_tgt_ge := C.tgt_tgt_ge
  src_comp_self := C.src_comp_self
  comp_tgt_self := C.comp_tgt_self
  src_comp := C.src_comp
  tgt_comp := C.tgt_comp
  src_comp_gt := C.src_comp_gt
  tgt_comp_gt := C.tgt_comp_gt
  assoc := C.assoc
  assoc' := C.assoc'
  interchange := C.interchange

/-- The same category in the words of the statement. -/
def InfCat.ofLib {X : Type u} (C : Lib.InfCat X) : InfCat X where
  src := C.src
  tgt := C.tgt
  comp := C.comp
  exists_dim := C.exists_dim
  src_src_lt := C.src_src_lt
  src_tgt_lt := C.src_tgt_lt
  tgt_src_lt := C.tgt_src_lt
  tgt_tgt_lt := C.tgt_tgt_lt
  src_src_ge := C.src_src_ge
  src_tgt_ge := C.src_tgt_ge
  tgt_src_ge := C.tgt_src_ge
  tgt_tgt_ge := C.tgt_tgt_ge
  src_comp_self := C.src_comp_self
  comp_tgt_self := C.comp_tgt_self
  src_comp := C.src_comp
  tgt_comp := C.tgt_comp
  src_comp_gt := C.src_comp_gt
  tgt_comp_gt := C.tgt_comp_gt
  assoc := C.assoc
  assoc' := C.assoc'
  interchange := C.interchange

namespace NUCat

/-- The same category without identities in the library. -/
def toLib (C : NUCat.{u}) : Lib.NUCat.{u} where
  carrier := C.carrier
  str := C.str.toLib
  nonUnital := ⟨C.src_dim, C.tgt_dim, C.comp_dim⟩

/-- The same category without identities in the words of the statement. -/
def ofLib (C : Lib.NUCat.{u}) : NUCat.{u} where
  carrier := C.carrier
  str := InfCat.ofLib C.str
  src_dim := C.nonUnital.src_dim
  tgt_dim := C.nonUnital.tgt_dim
  comp_dim := C.nonUnital.comp_dim

theorem ofLib_toLib (C : NUCat.{u}) : ofLib C.toLib = C := rfl

theorem toLib_ofLib (C : Lib.NUCat.{u}) : (ofLib C).toLib = C := rfl

variable {C D : NUCat.{u}} {n : ℕ}

theorem dim_toLib_eq_iff {x : C.carrier} : C.toLib.dim x = n ↔ C.str.HasDim n x :=
  Lib.NUCat.dim_eq_iff

theorem dim_toLib_lt_iff {x : C.carrier} :
    C.toLib.dim x < n ↔ ∃ m, m < n ∧ C.str.HasDim m x :=
  ⟨fun h => ⟨_, h, C.toLib.hasDim_dim x⟩,
    fun ⟨_, hm, h⟩ => Nat.lt_of_le_of_lt (Nat.le_of_eq (dim_toLib_eq_iff.2 h)) hm⟩

/-! ## Functors -/

/-- The same functor in the library. -/
def Hom.toLib (f : Hom C D) : Lib.NUCat.Hom C.toLib D.toLib where
  toFun := f.toFun
  map_src := f.map_src
  map_tgt := f.map_tgt
  map_comp := f.map_comp
  map_dim := f.map_dim

/-- The same functor in the words of the statement. -/
def Hom.ofLib (f : Lib.NUCat.Hom C.toLib D.toLib) : Hom C D where
  toFun := f.toFun
  map_src := f.map_src
  map_tgt := f.map_tgt
  map_comp := f.map_comp
  map_dim := f.map_dim

/-- A functor on the arrows below `n`, in the library. -/
def HomBelow.toLib (F : HomBelow C D n) : Lib.NUCat.Hom (C.toLib.below n) D.toLib where
  toFun x := F.toFun ⟨x.1, dim_toLib_lt_iff.1 x.2⟩
  map_src k x := F.map_src k ⟨x.1, dim_toLib_lt_iff.1 x.2⟩
    ⟨((C.toLib.below n).str.src k x).1, dim_toLib_lt_iff.1 ((C.toLib.below n).str.src k x).2⟩ rfl
  map_tgt k x := F.map_tgt k ⟨x.1, dim_toLib_lt_iff.1 x.2⟩
    ⟨((C.toLib.below n).str.tgt k x).1, dim_toLib_lt_iff.1 ((C.toLib.below n).str.tgt k x).2⟩ rfl
  map_comp k x y h := F.map_comp k ⟨x.1, dim_toLib_lt_iff.1 x.2⟩ ⟨y.1, dim_toLib_lt_iff.1 y.2⟩
    ⟨((C.toLib.below n).str.comp k x y h).1,
      dim_toLib_lt_iff.1 ((C.toLib.below n).str.comp k x y h).2⟩ (congrArg Subtype.val h) rfl
  map_dim m x h := by
    have h' := Lib.NUCat.below_hasDim.1 h
    exact F.map_dim m ⟨x.1, dim_toLib_lt_iff.1 x.2⟩ h'

/-- A functor on the arrows below `n`, in the words of the statement. -/
def HomBelow.ofLib (f : Lib.NUCat.Hom (C.toLib.below n) D.toLib) : HomBelow C D n where
  toFun x := f.toFun ⟨x.1, dim_toLib_lt_iff.2 x.2⟩
  map_src k x y e := by
    have e' : (⟨y.1, dim_toLib_lt_iff.2 y.2⟩ : (C.toLib.below n).carrier) =
        (C.toLib.below n).str.src k ⟨x.1, dim_toLib_lt_iff.2 x.2⟩ := Subtype.ext e
    exact (congrArg f.toFun e').trans (f.map_src k _)
  map_tgt k x y e := by
    have e' : (⟨y.1, dim_toLib_lt_iff.2 y.2⟩ : (C.toLib.below n).carrier) =
        (C.toLib.below n).str.tgt k ⟨x.1, dim_toLib_lt_iff.2 x.2⟩ := Subtype.ext e
    exact (congrArg f.toFun e').trans (f.map_tgt k _)
  map_comp k x y z h e := by
    have h₁ : (C.toLib.below n).str.tgt k ⟨x.1, dim_toLib_lt_iff.2 x.2⟩ =
        (C.toLib.below n).str.src k ⟨y.1, dim_toLib_lt_iff.2 y.2⟩ := Subtype.ext h
    have e' : (⟨z.1, dim_toLib_lt_iff.2 z.2⟩ : (C.toLib.below n).carrier) =
        (C.toLib.below n).str.comp k ⟨x.1, dim_toLib_lt_iff.2 x.2⟩
          ⟨y.1, dim_toLib_lt_iff.2 y.2⟩ h₁ := Subtype.ext e
    obtain ⟨h₂, e₂⟩ := f.map_comp k _ _ h₁
    exact ⟨h₂, (congrArg f.toFun e').trans e₂⟩
  map_dim m x h := by
    have h' : (C.toLib.below n).str.HasDim m ⟨x.1, dim_toLib_lt_iff.2 x.2⟩ :=
      Lib.NUCat.below_hasDim.2 h
    exact f.map_dim m _ h'

theorem HomBelow.ofLib_toLib (F : HomBelow C D n) : HomBelow.ofLib F.toLib = F := rfl

theorem HomBelow.toLib_ofLib (f : Lib.NUCat.Hom (C.toLib.below n) D.toLib) :
    (HomBelow.ofLib f).toLib = f := rfl

/-! ## Polygraphs -/

variable {gen : C.carrier → Prop}

/-- Fitting values for the generators, in the library. -/
def genValues (F : HomBelow C D n) (v : ∀ x, gen x → C.str.HasDim n x → D.carrier)
    (hv : ∀ x hx hd, F.Fits x (v x hx hd)) :
    Lib.NUCat.GenValues C.toLib gen F.toLib where
  val x hx hd := v x hx (dim_toLib_eq_iff.1 hd)
  dim_val x hx hd := dim_toLib_eq_iff.2 (hv x hx (dim_toLib_eq_iff.1 hd)).1
  bd_val x hx hd e j hj :=
    match e with
    | false => ((hv x hx (dim_toLib_eq_iff.1 hd)).2 j ⟨(C.toLib.lowBd hj false x).1,
        dim_toLib_lt_iff.1 (C.toLib.lowBd hj false x).2⟩ hj).1 rfl
    | true => ((hv x hx (dim_toLib_eq_iff.1 hd)).2 j ⟨(C.toLib.lowBd hj true x).1,
        dim_toLib_lt_iff.1 (C.toLib.lowBd hj true x).2⟩ hj).2 rfl

/-- The values of the library fit in the sense of the statement. -/
theorem fits_ofLib {f : Lib.NUCat.Hom (C.toLib.below n) D.toLib}
    (φ : Lib.NUCat.GenValues C.toLib gen f) (x : C.carrier) (hx : gen x)
    (hd : C.str.HasDim n x) :
    (HomBelow.ofLib f).Fits x (φ.val x hx (dim_toLib_eq_iff.2 hd)) := by
  refine ⟨dim_toLib_eq_iff.1 (φ.dim_val x hx (dim_toLib_eq_iff.2 hd)), fun k z hk => ⟨fun e => ?_,
    fun e => ?_⟩⟩
  · have e' : C.toLib.lowBd hk false x = ⟨z.1, dim_toLib_lt_iff.2 z.2⟩ := Subtype.ext e.symm
    exact (φ.bd_val x hx (dim_toLib_eq_iff.2 hd) false k hk).trans (congrArg f.toFun e')
  · have e' : C.toLib.lowBd hk true x = ⟨z.1, dim_toLib_lt_iff.2 z.2⟩ := Subtype.ext e.symm
    exact (φ.bd_val x hx (dim_toLib_eq_iff.2 hd) true k hk).trans (congrArg f.toFun e')

/-- **Being a polygraph means the same in the statement and in the library.** -/
theorem isPolygraph_toLib_iff : C.toLib.IsPolygraph gen ↔ C.IsPolygraph gen := by
  constructor
  · intro h n E F v hv
    obtain ⟨G, hG, uniq⟩ := h n E.toLib F.toLib (genValues F v hv)
    refine ⟨HomBelow.ofLib G, ⟨fun x y e => ?_, fun x hx hd => ?_⟩, fun G' hG' => ?_⟩
    · have hx : C.toLib.dim x.1 < n := dim_toLib_lt_iff.2 x.2
      have e' : (⟨y.1, dim_toLib_lt_iff.2 y.2⟩ : (C.toLib.below (n + 1)).carrier) =
          ⟨x.1, Nat.lt_succ_of_lt hx⟩ := Subtype.ext e
      exact (congrArg G.toFun e').trans (hG.old x.1 hx)
    · exact hG.gens x.1 hx (dim_toLib_eq_iff.2 hd)
    · have e : G'.toLib = G := uniq G'.toLib
        ⟨fun x hx => hG'.1 ⟨x, dim_toLib_lt_iff.1 hx⟩
            ⟨x, dim_toLib_lt_iff.1 (Nat.lt_succ_of_lt hx)⟩ rfl,
          fun x hx hd => hG'.2 ⟨x, dim_toLib_lt_iff.1 (Nat.lt_succ_of_le (Nat.le_of_eq hd))⟩ hx
            (dim_toLib_eq_iff.1 hd)⟩
      exact congrArg HomBelow.ofLib e
  · intro h n E f φ
    obtain ⟨G, hG, uniq⟩ := h n (ofLib E) (HomBelow.ofLib (D := ofLib E) f)
      (fun x hx hd => φ.val x hx (dim_toLib_eq_iff.2 hd)) (fits_ofLib (D := ofLib E) φ)
    refine ⟨G.toLib, ⟨fun x hx => ?_, fun x hx hd => ?_⟩, fun G' hG' => ?_⟩
    · exact hG.1 ⟨x, dim_toLib_lt_iff.1 hx⟩
        ⟨x, dim_toLib_lt_iff.1 (Nat.lt_succ_of_lt hx)⟩ rfl
    · exact hG.2 ⟨x, dim_toLib_lt_iff.1 (Nat.lt_succ_of_le (Nat.le_of_eq hd))⟩ hx
        (dim_toLib_eq_iff.1 hd)
    · have e : HomBelow.ofLib (D := ofLib E) G' = G := uniq (HomBelow.ofLib (D := ofLib E) G')
        ⟨fun x y e => by
            have hx : C.toLib.dim x.1 < n := dim_toLib_lt_iff.2 x.2
            have e' : (⟨y.1, dim_toLib_lt_iff.2 y.2⟩ : (C.toLib.below (n + 1)).carrier) =
                ⟨x.1, Nat.lt_succ_of_lt hx⟩ := Subtype.ext e
            exact (congrArg G'.toFun e').trans (hG'.old x.1 hx),
          fun x hx hd => hG'.gens x.1 hx (dim_toLib_eq_iff.2 hd)⟩
      exact congrArg HomBelow.toLib e

end NUCat

end HenryConjecture641
