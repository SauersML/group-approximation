/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.Poly.PolyCat

/-!
# An acyclic fibration over `N(C)` gives a trivial fibration over `C`

Let `s : X → N(C)` be an acyclic fibration of polygraphs. Then the functor from the free category on
`X` to `C` is a trivial fibration (`Polygraph.AcyclicFib.trivFib`).

*Proof.* Given are a sphere of `X` in dimension `n` and an arrow `d` of `C` over its ends.

* The arrows of `X` below `n` form a polygraph `L` (`NUCat.IsPolygraph.below`), and the sphere lies
  in it (`NUCat.exists_sphere_below`).
* Add to `L` a cell over each arrow of `C` of dimension at least `n`, for all possible ends
  (`Polygraph.fillUp`). This is a polygraph, and the arrows of `L` stay different in it, so `L` is
  included by a cofibration.
* It has a map to `N(C)`: a new cell goes to the generator with the right ends over the same arrow
  of `C` (`Polygraph.fillUpTo`).
* The square with `s` has a lift. It takes the new cell over `d` with the given ends to an arrow of
  `X` with these ends over `d`.

In S. Henry, arXiv:1807.02627, 6.2, polygraphs and categories without identities are compared by
weak model structures. This statement takes the place of that comparison here, with a direct proof.
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory

namespace HenryConjecture641.Lib

universe u

/-! ## The arrows of a polygraph below a dimension -/

namespace NUCat

variable {C D E X : NUCat.{u}}

/-- A functor from a category that has only arrows below `n`, as a functor to the arrows below
`n`. -/
def Hom.toBelow (f : Hom C D) {n : Nat} (h : ∀ x, C.dim x < n) : Hom C (D.below n) where
  toFun x := ⟨f.toFun x, Nat.lt_of_le_of_lt (Nat.le_of_eq (f.dim_map x)) (h x)⟩
  map_src k x := Subtype.ext (f.map_src k x)
  map_tgt k x := Subtype.ext (f.map_tgt k x)
  map_comp k x y e := by
    obtain ⟨a, e'⟩ := f.map_comp k x y e
    exact ⟨Subtype.ext a, Subtype.ext e'⟩
  map_dim m x e := below_hasDim.2 (f.map_dim m x e)

/-- The members of a sphere for a cell of dimension `n` lie below `n`. -/
theorem exists_sphere_below {n : Nat} (σ : C.Sphere n) :
    ∃ τ : (C.below n).Sphere n, τ.map (C.belowι n) = σ := by
  cases n with
  | zero => exact ⟨PUnit.unit, rfl⟩
  | succ m =>
    have h₁ : C.dim σ.1.1 < m + 1 := Nat.lt_succ_of_le (Nat.le_of_eq (dim_eq_iff.2 σ.2.1))
    have h₂ : C.dim σ.1.2 < m + 1 := Nat.lt_succ_of_le (Nat.le_of_eq (dim_eq_iff.2 σ.2.2.1))
    have h₃ : (C.below (m + 1)).Parallel m ⟨σ.1.1, h₁⟩ ⟨σ.1.2, h₂⟩ :=
      ⟨below_hasDim.2 σ.2.1, below_hasDim.2 σ.2.2.1,
        fun k hk => ⟨Subtype.ext (σ.2.2.2 k hk).1, Subtype.ext (σ.2.2.2 k hk).2⟩⟩
    exact ⟨⟨(⟨σ.1.1, h₁⟩, ⟨σ.1.2, h₂⟩), h₃⟩, Subtype.ext (Prod.ext rfl rfl)⟩

section Below

variable {p n : Nat}

variable (X) in
/-- For `n ≤ p` the arrows below `n` are the arrows below `n` among those below `p`. -/
def belowBelow (h : n ≤ p) : Hom (X.below n) ((X.below p).below n) :=
  (X.belowLE h).toBelow fun x => Nat.lt_of_le_of_lt (Nat.le_of_eq (X.below_dim x)) x.2

variable {gen : X.carrier → Prop} {F : Hom ((X.below p).below n) E}

/-- Values for the generators of dimension `n < p` among the arrows below `p` are values for all
generators of dimension `n`. -/
def GenValues.ofBelow (φ : GenValues (X.below p) (fun x => gen x.1) F) (h : n < p) :
    GenValues X gen ((X.belowBelow (Nat.le_of_lt h)).comp F) where
  val x hx hd := φ.val ⟨x, Nat.lt_of_le_of_lt (Nat.le_of_eq hd) h⟩ hx ((X.below_dim _).trans hd)
  dim_val x hx hd := φ.dim_val ⟨x, Nat.lt_of_le_of_lt (Nat.le_of_eq hd) h⟩ hx _
  bd_val x hx hd e j hj := by
    have h₁ : (X.below p).lowBd hj e ⟨x, Nat.lt_of_le_of_lt (Nat.le_of_eq hd) h⟩ =
        (X.belowBelow (Nat.le_of_lt h)).toFun (X.lowBd hj e x) :=
      Subtype.ext (Subtype.ext (X.below_bd e j _))
    exact (φ.bd_val ⟨x, Nat.lt_of_le_of_lt (Nat.le_of_eq hd) h⟩ hx _ e j hj).trans
      (congrArg F.toFun h₁)

/-- **The arrows of a polygraph below `p` form a polygraph.** -/
theorem IsPolygraph.below (hX : IsPolygraph X gen) (p : Nat) :
    IsPolygraph (X.below p) fun x => gen x.1 := by
  intro n E F φ
  rcases Nat.lt_or_ge n p with hn | hn
  · -- up to dimension `n` nothing has changed
    obtain ⟨K, hK, uK⟩ := hX n E ((X.belowBelow (Nat.le_of_lt hn)).comp F) (φ.ofBelow hn)
    have low (x : (X.below p).carrier) : X.dim x.1 = (X.below p).dim x := (X.below_dim x).symm
    refine ⟨((X.belowι p).below (n + 1)).comp K, ⟨fun x hx => ?_, fun x hx hd => ?_⟩,
      fun K' hK' => ?_⟩
    · exact hK.old x.1 (Nat.lt_of_le_of_lt (Nat.le_of_eq (low x)) hx)
    · exact hK.gens x.1 hx ((low x).trans hd)
    · have h : Extends ((X.belowBelow (Nat.le_of_lt hn)).comp F) (φ.ofBelow hn)
          ((X.belowBelow hn).comp K') :=
        ⟨fun x hx => hK'.old ⟨x, Nat.lt_trans hx hn⟩
            (Nat.lt_of_le_of_lt (Nat.le_of_eq (X.below_dim _)) hx),
          fun x hx hd => hK'.gens ⟨x, Nat.lt_of_le_of_lt (Nat.le_of_eq hd) hn⟩ hx
            ((X.below_dim _).trans hd)⟩
      have e := uK _ h
      refine Hom.ext (funext fun x => ?_)
      exact congrFun (congrArg Hom.toFun e) (((X.belowι p).below (n + 1)).toFun x)
  · -- all arrows lie below `n`
    have all (x : (X.below p).carrier) : (X.below p).dim x < n :=
      Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_of_eq (X.below_dim x)) x.2) hn
    have all' (x : ((X.below p).below (n + 1)).carrier) : ((X.below p).below (n + 1)).dim x < n :=
      Nat.lt_of_le_of_lt (Nat.le_of_eq ((X.below p).below_dim x)) (all x.1)
    exact ⟨(((X.below p).belowι (n + 1)).toBelow all').comp F,
      ⟨fun _ _ => rfl, fun x _ hd => absurd hd (Nat.ne_of_lt (all x))⟩,
      fun K hK => Hom.ext (funext fun x => hK.old x.1 (all x.1))⟩

end Below

/-! ## Reading off the filler from a lift -/

/-- Let `K` be a functor from `Cells.cat c G` to `X`, over `C` and equal to `ι` on `U`. Then a
sphere of `U` for an arrow `d` in `G` has a filler in `X` over `d`. -/
theorem exists_fill_of_lift {U : NUCat.{u}} {π : Hom X C} {ι : Hom U X} {c : Hom U C}
    {G : C.carrier → Prop} (hc : ι.comp π = c) {K : Hom (Cells.cat c G) X}
    (h₁ : (Cells.inn c G).comp K = ι) (h₂ : K.comp π = Cells.out c G) {n : Nat} (τ : U.Sphere n)
    {d : C.carrier} (hG : G d) (hd : C.Fills n ((τ.map ι).map π) d) :
    ∃ a, X.Fills n (τ.map ι) a ∧ π.toFun a = d := by
  have e₁ : (τ.map (Cells.inn c G)).map (Cells.out c G) = (τ.map ι).map π := by
    rw [← Sphere.map_comp, ← Sphere.map_comp, Cells.inn_comp_out, hc]
  have e₂ : (τ.map (Cells.inn c G)).map K = τ.map ι := by
    rw [← Sphere.map_comp, h₁]
  have hd' : C.Fills n ((τ.map (Cells.inn c G)).map (Cells.out c G)) d := by
    rw [e₁]
    exact hd
  have h₃ := (Cells.cell_fills (τ.map (Cells.inn c G)) hG hd').map K
  rw [e₂] at h₃
  have h₄ : (K.comp π).toFun (Cells.cell n (τ.map (Cells.inn c G)) d hG hd') =
      (Cells.out c G).toFun (Cells.cell n (τ.map (Cells.inn c G)) d hG hd') := by
    rw [h₂]
  exact ⟨_, h₃, h₄.trans (Cells.out_cell (τ.map (Cells.inn c G)) hG hd')⟩

end NUCat

/-! ## The square -/

namespace Polygraph

/-- The arrows of a polygraph below `n`. -/
def below (X : Polygraph.{u}) (n : Nat) : Polygraph.{u} :=
  ⟨X.cat.below n, fun x => X.gen x.1, X.isPoly.below n⟩

/-- Their inclusion. -/
def belowHom (X : Polygraph.{u}) (n : Nat) : X.below n ⟶ X :=
  ⟨X.cat.belowι n, fun _ h => h⟩

variable {L X : Polygraph.{u}} {C : NUCat.{u}}

/-- The functor to `C` that belongs to a map to `N(C)`. -/
noncomputable abbrev under (g : L ⟶ ofCat C) : NUCat.Hom L.cat C :=
  NUCat.Hom.comp g.functor (NUCat.polyTo C)

variable (C) in
/-- The arrows of `C` of dimension at least `n`. -/
abbrev upFrom (n : Nat) (d : C.carrier) : Prop := n ≤ C.dim d

variable (g : L ⟶ ofCat C) (n : Nat)

/-- `L` with a new cell over each arrow of `C` of dimension at least `n`, for all possible ends. -/
noncomputable def fillUp : Polygraph.{u} :=
  ⟨NUCat.Cells.cat (under g) (upFrom C n), NUCat.Cells.Gen (under g) (upFrom C n) L.gen,
    NUCat.Cells.isPolygraph L.isPoly⟩

/-- The inclusion of `L`. -/
noncomputable def toFillUp : L ⟶ fillUp g n :=
  ⟨NUCat.Cells.inn (under g) (upFrom C n), fun _ h => NUCat.Cells.gen_inn h⟩

/-- If `L` has only arrows below `n`, its generators stay different. -/
theorem toFillUp_cofibration (hL : ∀ a, L.cat.dim a < n) : Cofibration (toFillUp g n) :=
  fun _ _ _ _ h => NUCat.Cells.inn_injective (c := under g) (G := upFrom C n) (p := n)
    (fun _ hd => hd) hL h

/-- `N(C)` as a test category: the filler over an arrow is the generator over it. -/
noncomputable def genTest : NUCat.Cells.Test (under g) (upFrom C n) where
  D := NUCat.polyOf C
  inn := g.functor
  out := NUCat.polyTo C
  comm := rfl
  fill _ σ _ _ h := (NUCat.exists_polyGen σ h).choose
  fills _ σ _ _ h := (NUCat.exists_polyGen σ h).choose_spec.1.2.1
  out_fill _ σ _ _ h := (NUCat.exists_polyGen σ h).choose_spec.1.2.2

theorem polyGen_fill {m : Nat} (σ : (NUCat.polyOf C).Sphere m) {d : C.carrier} (hd : upFrom C n d)
    (h : C.Fills m (σ.map (NUCat.polyTo C)) d) :
    NUCat.polyGen C ((genTest g n).fill m σ d hd h) :=
  (NUCat.exists_polyGen σ h).choose_spec.1.1

/-- The functor to `N(C)` takes generators to generators. -/
theorem polyGen_ev {x : (fillUp g n).cat.carrier} (hx : (fillUp g n).gen x) :
    NUCat.polyGen C ((NUCat.Cells.ev (genTest g n)).toFun x) := by
  rcases hx with ⟨a, ha, rfl⟩ | ⟨m, σ, d, hd, h, rfl⟩
  · exact Eq.mpr (congrArg (NUCat.polyGen C) (NUCat.Cells.ev_inn (genTest g n) a)) (g.map_gen a ha)
  · exact Eq.mpr (congrArg (NUCat.polyGen C) (NUCat.Cells.ev_cell (genTest g n) σ hd h))
      (polyGen_fill g n (σ.map (NUCat.Cells.ev (genTest g n))) hd
        (NUCat.Cells.fills_ev h (genTest g n)))

/-- The map to `N(C)` that extends `g`. -/
noncomputable def fillUpTo : fillUp g n ⟶ ofCat C :=
  ⟨NUCat.Cells.ev (genTest g n), fun _ h => polyGen_ev g n h⟩

theorem toFillUp_comp : toFillUp g n ≫ fillUpTo g n = g :=
  hom_ext (NUCat.Cells.inn_comp_ev (genTest g n))

/-! ## The theorem -/

variable {n} {s : X ⟶ ofCat C}

/-- The filler for a sphere that comes from a polygraph `L` with arrows below `n` only. -/
theorem AcyclicFib.exists_fill (hs : AcyclicFib s) (j : L ⟶ X) (hL : ∀ a, L.cat.dim a < n)
    (τ : L.cat.Sphere n) {d : C.carrier}
    (hd : C.Fills n ((τ.map j.functor).map (under s)) d) :
    ∃ a, X.cat.Fills n (τ.map j.functor) a ∧ (under s).toFun a = d := by
  obtain ⟨k, hk, hk'⟩ := hs.exists_lift (toFillUp_cofibration (j ≫ s) n hL)
    (toFillUp_comp (j ≫ s) n).symm
  have h₁ : (NUCat.Cells.inn (under (j ≫ s)) (upFrom C n)).comp k.functor = j.functor :=
    congrArg (fun z : L ⟶ X => z.functor) hk
  have h₂ : NUCat.Hom.comp k.functor s.functor = NUCat.Cells.ev (genTest (j ≫ s) n) :=
    congrArg (fun z : fillUp (j ≫ s) n ⟶ ofCat C => z.functor) hk'
  have h₃ : NUCat.Hom.comp k.functor (under s) = NUCat.Cells.out (under (j ≫ s)) (upFrom C n) :=
    (congrArg (fun F : NUCat.Hom (fillUp (j ≫ s) n).cat (NUCat.polyOf C) =>
      F.comp (NUCat.polyTo C)) h₂).trans (NUCat.Cells.ev_comp_out (genTest (j ≫ s) n))
  exact NUCat.exists_fill_of_lift (π := under s) (ι := j.functor) (c := under (j ≫ s))
    (G := upFrom C n) rfl (K := k.functor) h₁ h₃ τ
    (Nat.le_of_eq (NUCat.dim_eq_iff.2 hd.hasDim).symm) hd

/-- **An acyclic fibration `X → N(C)` gives a trivial fibration from the free category on `X` to
`C`.** -/
theorem AcyclicFib.trivFib (hs : AcyclicFib s) : NUCat.TrivFib (s.functor ≫ out C) := by
  intro n σ d hd
  obtain ⟨τ, rfl⟩ := NUCat.exists_sphere_below σ
  exact hs.exists_fill (X.belowHom n)
    (fun a => Nat.lt_of_le_of_lt (Nat.le_of_eq (X.cat.below_dim a)) a.2) τ hd

end Polygraph

end HenryConjecture641.Lib
