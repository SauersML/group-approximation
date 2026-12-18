/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.Poly.Ch
public import HenryConjecture641.StrictCat.Poly.Cells

/-!
# Polygraphs without identities, and adding cells to them

`NUCat.IsPolygraph X gen` says that the category `X` is free on the set `gen` of arrows, dimension
by dimension: a functor on the arrows below `n` and fitting values for the generators of dimension
`n` extend to exactly one functor on the arrows below `n + 1`. These polygraphs correspond to the
positive polygraphs of S. Henry, arXiv:1807.02627, 2.2.4, which live in categories with identities;
3.1.4 there says that categories without identities are the algebras for them. The comparison is
proved in `Agree.lean`.

* `NUCat.Cells.isPolygraph`: if `U` is a polygraph, then so is `Cells.cat c G`, with the generators
  of `U` and the new cells as generators.
* `NUCat.Cells.inn_injective`: if `U` has only arrows below `p` and `G` only arrows from `p` on,
  then the arrows of `U` stay different; and no new cell is an arrow of `U`
  (`NUCat.Cells.cell_ne_inn`).

*Proof.* Both use a test category that is a pullback. For the second statement it consists of the
pairs of an arrow of `Ch U p` and an arrow of `C` of the same dimension. For the first statement,
with a functor `F` on the arrows of `V` below `n`, it consists of the pairs of an arrow `v` of `V`
and an arrow `w` of `Ch E (n + 1)` with the same image in `Ch E n`; that is, both have the same
dimension, and for all `j < n` the ends of `w` in dimension `j` are the images under `F` of those of
`v` (`NUCat.toCh_eq_res_iff`).
-/

set_option autoImplicit false

@[expose] public section

namespace HenryConjecture641.Lib

universe u

namespace NUCat

/-! ## Polygraphs -/

/-- Values in `E` for the generators of dimension `n`, whose ends are the images under `F` of the
ends of the generator. -/
structure GenValues (X : NUCat.{u}) (gen : X.carrier → Prop) {n : Nat} {E : NUCat.{u}}
    (F : Hom (X.below n) E) where
  val : ∀ x, gen x → X.dim x = n → E.carrier
  dim_val : ∀ x hx hd, E.dim (val x hx hd) = n
  bd_val : ∀ x hx hd e j (hj : j < n), E.str.bd e j (val x hx hd) = F.toFun (X.lowBd hj e x)

/-- `F'` extends `F` and has the given values at the generators of dimension `n`. -/
structure Extends {X : NUCat.{u}} {gen : X.carrier → Prop} {n : Nat} {E : NUCat.{u}}
    (F : Hom (X.below n) E) (φ : GenValues X gen F) (F' : Hom (X.below (n + 1)) E) : Prop where
  old : ∀ x (hx : X.dim x < n), F'.toFun ⟨x, Nat.lt_succ_of_lt hx⟩ = F.toFun ⟨x, hx⟩
  gens : ∀ x hx (hd : X.dim x = n),
    F'.toFun ⟨x, Nat.lt_succ_of_le (Nat.le_of_eq hd)⟩ = φ.val x hx hd

/-- `X` is free on the arrows in `gen`. -/
def IsPolygraph (X : NUCat.{u}) (gen : X.carrier → Prop) : Prop :=
  ∀ (n : Nat) (E : NUCat.{u}) (F : Hom (X.below n) E) (φ : GenValues X gen F),
    ∃ F', Extends F φ F' ∧ ∀ F'', Extends F φ F'' → F'' = F'

/-- A category without arrows is a polygraph. -/
theorem isPolygraph_of_empty {X : NUCat.{u}} (no : X.carrier → False) (gen : X.carrier → Prop) :
    IsPolygraph X gen := fun _ _ _ _ =>
  ⟨ofNothing fun x => no x.1, ⟨fun x => (no x).elim, fun x => (no x).elim⟩,
    fun _ _ => Hom.ext (funext fun x => (no x.1).elim)⟩

variable {X E : NUCat.{u}} {n : Nat}

theorem GenValues.congr {gen : X.carrier → Prop} {F : Hom (X.below n) E} (φ : GenValues X gen F)
    {x y : X.carrier} (e : x = y) (hx : gen x) (hy : gen y) (dx : X.dim x = n)
    (dy : X.dim y = n) : φ.val x hx dx = φ.val y hy dy := by
  subst e
  rfl

/-- In `Ch E n` a generator of dimension `n` and its value are the same. -/
theorem GenValues.toCh_eq {gen : X.carrier → Prop} {F : Hom (X.below n) E} (φ : GenValues X gen F)
    {x : X.carrier} (hx : gen x) (hd : X.dim x = n) :
    F.toCh.toFun x = (intoCh E n).toFun (φ.val x hx hd) := by
  have key (e : Bool) (j : Nat) (hj : j < n) : (Ch E n).str.bd e j (F.toCh.toFun x) =
      (Ch E n).str.bd e j ((intoCh E n).toFun (φ.val x hx hd)) := by
    refine (F.toCh.map_bd e j x).symm.trans (Eq.trans ?_ ((intoCh E n).map_bd e j _))
    exact (toCh_of_lt F (X.lowBd hj e x).2).trans
      (congrArg (intoCh E n).toFun (φ.bd_val x hx hd e j hj).symm)
  exact eq_of_parallel_ch (Nat.le_refl n)
    ⟨dim_eq_iff.1 ((F.toCh.dim_map x).trans hd),
      dim_eq_iff.1 (((intoCh E n).dim_map _).trans (φ.dim_val x hx hd)),
      fun j hj => ⟨key false j hj, key true j hj⟩⟩

namespace Cells

variable {U C : NUCat.{u}} {c : Hom U C} {G : C.carrier → Prop}

/-! ## The arrows of `U` stay different -/

section Old

variable {p : Nat} (hG : ∀ g, G g → p ≤ C.dim g)

variable (c) in
/-- Pairs of an arrow of `Ch U p` and an arrow of `C` of the same dimension. -/
noncomputable def oldTest : Test c G where
  D := pb (toTerminal (Ch U p)) (toTerminal C)
  inn := pbLift (intoCh U p) c (terminal_hom_ext _ _)
  out := pbSnd _ _
  comm := rfl
  fill m σ g hg h :=
    have hm : p ≤ m := Nat.le_trans (hG g hg) (Nat.le_of_eq (dim_eq_iff.2 h.hasDim))
    ⟨((exists_fills_ch hm (σ.map (pbFst _ _))).choose, g), terminal_ext
      (((toTerminal (Ch U p)).dim_map _).trans
        ((dim_eq_iff.2 (exists_fills_ch hm (σ.map (pbFst _ _))).choose_spec.1.hasDim).trans
          ((dim_eq_iff.2 h.hasDim).symm.trans ((toTerminal C).dim_map g).symm)))⟩
  fills m σ g hg h :=
    have hm : p ≤ m := Nat.le_trans (hG g hg) (Nat.le_of_eq (dim_eq_iff.2 h.hasDim))
    pb_fills (exists_fills_ch hm (σ.map (pbFst _ _))).choose_spec.1 h
  out_fill _ _ _ _ _ := rfl

include hG in
/-- **The arrows of `U` stay different**, if they lie below `p` and `G` from `p` on. -/
theorem inn_injective (hU : ∀ a, U.dim a < p) {a b : U.carrier}
    (h : (inn c G).toFun a = (inn c G).toFun b) : a = b := by
  have h₁ : (oldTest c hG).inn.toFun a = (oldTest c hG).inn.toFun b :=
    (ev_inn (oldTest c hG) a).symm.trans
      ((congrArg (ev (oldTest c hG)).toFun h).trans (ev_inn (oldTest c hG) b))
  have h₂ : (intoCh U p).toFun a = (intoCh U p).toFun b :=
    congrArg (fun z : (pb (toTerminal (Ch U p)) (toTerminal C)).carrier => z.1.1) h₁
  exact intoCh_injective (hU a) (hU b) h₂

include hG in
/-- No new cell is an arrow of `U`. -/
theorem cell_ne_inn (hU : ∀ a, U.dim a < p) {m : Nat} (σ : (cat c G).Sphere m) {g : C.carrier}
    (hg : G g) (h : C.Fills m (σ.map (out c G)) g) (a : U.carrier) :
    cell m σ g hg h ≠ (inn c G).toFun a := fun e => by
  have h₁ := congrArg (cat c G).dim e
  have h₂ := dim_cell σ hg h
  have h₃ := (inn c G).dim_map a
  have h₄ := hG g hg
  have h₅ := dim_eq_iff.2 h.hasDim
  have h₆ := hU a
  omega

end Old

/-! ## The generators -/

variable (c G) in
/-- The generators of `U` and the new cells. -/
def Gen (gen : U.carrier → Prop) (x : (cat c G).carrier) : Prop :=
  (∃ a, gen a ∧ (inn c G).toFun a = x) ∨ ∃ n σ g hg h, cell n σ g hg h = x

theorem gen_inn {gen : U.carrier → Prop} {a : U.carrier} (ha : gen a) :
    Gen c G gen ((inn c G).toFun a) := Or.inl ⟨a, ha, rfl⟩

theorem gen_cell (gen : U.carrier → Prop) {m : Nat} (σ : (cat c G).Sphere m) {g : C.carrier}
    (hg : G g) (h : C.Fills m (σ.map (out c G)) g) : Gen c G gen (cell m σ g hg h) :=
  Or.inr ⟨m, σ, g, hg, h, rfl⟩

variable {gen : U.carrier → Prop} {F : Hom ((cat c G).below n) E}
  (φ : GenValues (cat c G) (Gen c G gen) F)

/-! ## The second member of a filler -/

/-- An arrow over `F.toCh v` has the right ends if `v` has them, up to dimension `n`. -/
theorem fills_snd {m : Nat} (hm : m ≤ n) (σ : (pb F.toCh (res E n)).Sphere m)
    {v : (cat c G).carrier} (hv : (cat c G).Fills m (σ.map (pbFst _ _)) v)
    {w : (Ch E (n + 1)).carrier} (hw : F.toCh.toFun v = (res E n).toFun w) :
    (Ch E (n + 1)).Fills m (σ.map (pbSnd _ _)) w := by
  have hd : (Ch E (n + 1)).dim w = m := ((res E n).dim_map w).symm.trans
    ((congrArg (Ch E n).dim hw).symm.trans ((F.toCh.dim_map v).trans (dim_eq_iff.2 hv.hasDim)))
  cases m with
  | zero => exact dim_eq_iff.1 hd
  | succ m =>
    have hs : (cat c G).str.src m v = σ.1.1.1.1 := hv.2.1
    have ht : (cat c G).str.tgt m v = σ.1.2.1.1 := hv.2.2
    have key (e : Bool) (z : (pb F.toCh (res E n)).carrier)
        (hz : (cat c G).str.bd e m v = z.1.1) : (Ch E (n + 1)).str.bd e m w = z.1.2 := by
      have h₁ := (Ch E (n + 1)).dim_bd e m w
      have h₂ := (cat c G).dim_bd e m v
      have h₃ := dim_eq_iff.2 hv.hasDim
      have h₄ := (congrArg (cat c G).dim hz).symm
      have h₅ := (F.toCh.dim_map z.1.1).symm.trans
        ((congrArg (Ch E n).dim z.2).trans ((res E n).dim_map z.1.2))
      refine res_injective (by omega) (by omega) ?_
      exact ((res E n).map_bd e m w).trans ((congrArg ((Ch E n).str.bd e m) hw).symm.trans
        ((F.toCh.map_bd e m v).symm.trans ((congrArg F.toCh.toFun hz).trans z.2)))
    exact ⟨dim_eq_iff.1 hd, key false σ.1.1 hs, key true σ.1.2 ht⟩

/-- The second member of the filler over the cell `v`: below `n` the image under `F`, in dimension
`n` the given value, above `n` the only arrow that fits. -/
theorem exists_snd {m : Nat} (σ : (pb F.toCh (res E n)).Sphere m) {v : (cat c G).carrier}
    (hv : (cat c G).Fills m (σ.map (pbFst _ _)) v) (hg : Gen c G gen v) :
    ∃ w, (Ch E (n + 1)).Fills m (σ.map (pbSnd _ _)) w ∧ F.toCh.toFun v = (res E n).toFun w ∧
      ∀ hd : (cat c G).dim v = n, w = (intoCh E (n + 1)).toFun (φ.val v hg hd) := by
  have dv : (cat c G).dim v = m := dim_eq_iff.2 hv.hasDim
  rcases Nat.lt_trichotomy m n with hm | hm | hm
  · have hv' : (cat c G).dim v < n := by omega
    have hw : F.toCh.toFun v =
        (res E n).toFun ((intoCh E (n + 1)).toFun (F.toFun ⟨v, hv'⟩)) :=
      (toCh_of_lt F hv').trans (res_intoCh _).symm
    exact ⟨_, fills_snd (Nat.le_of_lt hm) σ hv hw, hw, fun hd => absurd hd (by omega)⟩
  · have hd : (cat c G).dim v = n := dv.trans hm
    have hw : F.toCh.toFun v = (res E n).toFun ((intoCh E (n + 1)).toFun (φ.val v hg hd)) :=
      (φ.toCh_eq hg hd).trans (res_intoCh _).symm
    exact ⟨_, fills_snd (Nat.le_of_eq hm) σ hv hw, hw, fun _ => rfl⟩
  · obtain ⟨w, hw, -⟩ := exists_fills_ch (E := E) (n := n + 1) hm (σ.map (pbSnd _ _))
    have h₁ := hv.map F.toCh
    have h₂ := hw.map (res E n)
    rw [← Sphere.map_comp, pb_square, Sphere.map_comp] at h₁
    exact ⟨w, hw, fills_ch_unique (Nat.le_of_lt hm) h₁ h₂, fun hd => absurd hd (by omega)⟩

/-! ## The extension -/

/-- What lies over `g` for a sphere of pairs lies over `g` for the first members. -/
theorem fills_fst {m : Nat} (σ : (pb F.toCh (res E n)).Sphere m) {g : C.carrier}
    (h : C.Fills m (σ.map ((pbFst F.toCh (res E n)).comp (out c G))) g) :
    C.Fills m ((σ.map (pbFst F.toCh (res E n))).map (out c G)) g := by
  rw [← Sphere.map_comp]
  exact h

/-- Pairs of an arrow of `V` and an arrow of `Ch E (n + 1)` with the same image in `Ch E n`. -/
noncomputable def pairTest (H : Hom U (Ch E (n + 1)))
    (hH : (inn c G).comp F.toCh = H.comp (res E n)) : Test c G where
  D := pb F.toCh (res E n)
  inn := pbLift (inn c G) H hH
  out := (pbFst _ _).comp (out c G)
  comm := inn_comp_out
  fill m σ g hg h :=
    ⟨(cell m (σ.map (pbFst _ _)) g hg (fills_fst σ h),
      (exists_snd φ σ (cell_fills _ hg (fills_fst σ h)) (gen_cell gen _ hg _)).choose),
      (exists_snd φ σ (cell_fills _ hg (fills_fst σ h)) (gen_cell gen _ hg _)).choose_spec.2.1⟩
  fills _ σ _ hg h := pb_fills (cell_fills _ hg (fills_fst σ h))
    (exists_snd φ σ (cell_fills _ hg (fills_fst σ h)) (gen_cell gen _ hg _)).choose_spec.1
  out_fill _ σ _ hg h := out_cell _ hg (fills_fst σ h)

section Extension

variable (H : Hom U (Ch E (n + 1))) (hH : (inn c G).comp F.toCh = H.comp (res E n))

/-- The first member of the pair that belongs to `v` is `v`. -/
theorem ev_comp_fst : (ev (pairTest φ H hH)).comp (pbFst F.toCh (res E n)) = Hom.id (cat c G) :=
  hom_ext (fun a => congrArg (pbFst F.toCh (res E n)).toFun (ev_inn (pairTest φ H hH) a))
    fun _ σ _ hg h hσ => by
      have h₁ := congrArg (pbFst F.toCh (res E n)).toFun (ev_cell (pairTest φ H hH) σ hg h)
      have h₂ : (σ.map (ev (pairTest φ H hH))).map (pbFst F.toCh (res E n)) = σ :=
        (Sphere.map_comp _ _ σ).symm.trans (hσ.trans (Sphere.map_id σ))
      exact h₁.trans (cell_congr h₂ hg (fills_fst _ (fills_ev h (pairTest φ H hH))) h)

/-- The functor `V → Ch E (n + 1)` that belongs to the extension. -/
noncomputable def extension : Hom (cat c G) (Ch E (n + 1)) :=
  (ev (pairTest φ H hH)).comp (pbSnd F.toCh (res E n))

theorem extension_comp_res : (extension φ H hH).comp (res E n) = F.toCh :=
  (congrArg (fun f : Hom (pb F.toCh (res E n)) (Ch E n) => (ev (pairTest φ H hH)).comp f)
    (pb_square F.toCh (res E n))).symm.trans
    (congrArg (fun f : Hom (cat c G) (cat c G) => f.comp F.toCh) (ev_comp_fst φ H hH))

theorem extension_inn (a : U.carrier) :
    (extension φ H hH).toFun ((inn c G).toFun a) = H.toFun a :=
  congrArg (pbSnd F.toCh (res E n)).toFun (ev_inn (pairTest φ H hH) a)

theorem extension_cell {m : Nat} (σ : (cat c G).Sphere m) {g : C.carrier} (hg : G g)
    (h : C.Fills m (σ.map (out c G)) g) (hd : (cat c G).dim (cell m σ g hg h) = n) :
    (extension φ H hH).toFun (cell m σ g hg h) =
      (intoCh E (n + 1)).toFun (φ.val (cell m σ g hg h) (gen_cell gen σ hg h) hd) := by
  let i := pairTest φ H hH
  have e := ev_cell i σ hg h
  -- the first member is the cell itself
  have e₁ : cell m ((σ.map (ev i)).map (pbFst F.toCh (res E n))) g hg
      (fills_fst (σ.map (ev i)) (fills_ev h i)) = cell m σ g hg h :=
    (congrArg (pbFst F.toCh (res E n)).toFun e).symm.trans
      (congrFun (congrArg Hom.toFun (ev_comp_fst φ H hH)) _)
  have h₀ := fills_fst (σ.map (ev i)) (fills_ev h i)
  have h₁ := (exists_snd φ (σ.map (ev i)) (cell_fills _ hg h₀)
    (gen_cell gen _ hg h₀)).choose_spec.2.2 ((congrArg (cat c G).dim e₁).trans hd)
  exact (congrArg (pbSnd F.toCh (res E n)).toFun e).trans
    (h₁.trans (congrArg (intoCh E (n + 1)).toFun (φ.congr e₁
      (gen_cell gen _ hg h₀) (gen_cell gen σ hg h)
      ((congrArg (cat c G).dim e₁).trans hd) hd)))

end Extension

/-- The given values, on the generators of `U`. -/
noncomputable def oldValues : GenValues U gen (((inn c G).below n).comp F) where
  val a ha hd := φ.val ((inn c G).toFun a) (gen_inn ha) (((inn c G).dim_map a).trans hd)
  dim_val a ha hd := φ.dim_val ((inn c G).toFun a) (gen_inn ha) (((inn c G).dim_map a).trans hd)
  bd_val a ha hd e j hj :=
    (φ.bd_val ((inn c G).toFun a) (gen_inn ha) (((inn c G).dim_map a).trans hd) e j hj).trans
      (congrArg F.toFun (Subtype.ext ((inn c G).map_bd e j a).symm))

/-- An extension on `V` gives one on `U`. -/
theorem extends_inn {F' : Hom ((cat c G).below (n + 1)) E} (h : Extends F φ F') :
    Extends (((inn c G).below n).comp F) (oldValues φ) (((inn c G).below (n + 1)).comp F') where
  old a ha := h.old ((inn c G).toFun a) (Nat.lt_of_le_of_lt (Nat.le_of_eq ((inn c G).dim_map a)) ha)
  gens a ha hd := h.gens ((inn c G).toFun a) (gen_inn ha) (((inn c G).dim_map a).trans hd)

/-- There is at most one extension. -/
theorem extends_unique (hU : IsPolygraph U gen) {A B : Hom ((cat c G).below (n + 1)) E}
    (hA : Extends F φ A) (hB : Extends F φ B) : A = B := by
  refine toCh_injective (hom_ext (fun a => ?_) fun m σ g hg h hσ => ?_)
  · obtain ⟨_, -, uK⟩ := hU n E (((inn c G).below n).comp F) (oldValues φ)
    have e : ((inn c G).below (n + 1)).comp A = ((inn c G).below (n + 1)).comp B :=
      (uK _ (extends_inn φ hA)).trans (uK _ (extends_inn φ hB)).symm
    have e' : (inn c G).comp A.toCh = (inn c G).comp B.toCh :=
      (toCh_comp (inn c G) A).symm.trans
        ((congrArg (fun K : Hom (U.below (n + 1)) E => K.toCh) e).trans (toCh_comp (inn c G) B))
    exact congrFun (congrArg Hom.toFun e') a
  · have hd := dim_cell σ hg h
    have same (hx : (cat c G).dim (cell m σ g hg h) < n + 1)
        (e : A.toFun ⟨_, hx⟩ = B.toFun ⟨_, hx⟩) :
        A.toCh.toFun (cell m σ g hg h) = B.toCh.toFun (cell m σ g hg h) :=
      (toCh_of_lt A hx).trans ((congrArg (intoCh E (n + 1)).toFun e).trans (toCh_of_lt B hx).symm)
    rcases Nat.lt_trichotomy m n with hm | hm | hm
    · have hx : (cat c G).dim (cell m σ g hg h) < n := by omega
      exact same (Nat.lt_succ_of_lt hx) ((hA.old _ hx).trans (hB.old _ hx).symm)
    · have hx : (cat c G).dim (cell m σ g hg h) = n := hd.trans hm
      exact same (Nat.lt_succ_of_le (Nat.le_of_eq hx))
        ((hA.gens _ (gen_cell gen σ hg h) hx).trans (hB.gens _ (gen_cell gen σ hg h) hx).symm)
    · have h₁ := (cell_fills σ hg h).map A.toCh
      have h₂ := (cell_fills σ hg h).map B.toCh
      rw [← hσ] at h₂
      exact fills_ch_unique hm h₁ h₂

/-- **Adding cells to a polygraph gives a polygraph.** -/
theorem isPolygraph (hU : IsPolygraph U gen) : IsPolygraph (cat c G) (Gen c G gen) := by
  intro n E F φ
  obtain ⟨K, hK, -⟩ := hU n E (((inn c G).below n).comp F) (oldValues φ)
  have hH : (inn c G).comp F.toCh = K.toCh.comp (res E n) := ch_hom_ext fun a ha => by
    have ha' : (cat c G).dim ((inn c G).toFun a) < n :=
      Nat.lt_of_le_of_lt (Nat.le_of_eq ((inn c G).dim_map a)) ha
    exact (toCh_of_lt F ha').trans ((congrArg (intoCh E n).toFun (hK.old a ha)).symm.trans
      ((res_intoCh _).symm.trans
        (congrArg (res E n).toFun (toCh_of_lt K (Nat.lt_succ_of_lt ha))).symm))
  obtain ⟨F', hF'⟩ := exists_toCh (extension φ K.toCh hH)
  -- the values of `F'`, seen in `Ch E (n + 1)`
  have val (x : (cat c G).carrier) (hx : (cat c G).dim x < n + 1) :
      (intoCh E (n + 1)).toFun (F'.toFun ⟨x, hx⟩) = (extension φ K.toCh hH).toFun x :=
    (toCh_of_lt F' hx).symm.trans (congrFun (congrArg Hom.toFun hF') x)
  have dF' (x : (cat c G).carrier) (hx : (cat c G).dim x < n + 1) :
      E.dim (F'.toFun ⟨x, hx⟩) = (cat c G).dim x := (F'.dim_map _).trans (below_dim _ _)
  -- on the arrows below `n`
  have old (x : (cat c G).carrier) (hx : (cat c G).dim x < n) :
      F'.toFun ⟨x, Nat.lt_succ_of_lt hx⟩ = F.toFun ⟨x, hx⟩ := by
    have h₁ : (intoCh E n).toFun (F'.toFun ⟨x, Nat.lt_succ_of_lt hx⟩) =
        (intoCh E n).toFun (F.toFun ⟨x, hx⟩) :=
      (res_intoCh _).symm.trans ((congrArg (res E n).toFun (val x (Nat.lt_succ_of_lt hx))).trans
        ((congrFun (congrArg Hom.toFun (extension_comp_res φ K.toCh hH)) x).trans
          (toCh_of_lt F hx)))
    have h₂ := dF' x (Nat.lt_succ_of_lt hx)
    have h₃ : E.dim (F.toFun ⟨x, hx⟩) = (cat c G).dim x := (F.dim_map _).trans (below_dim _ _)
    exact intoCh_injective (by omega) (by omega) h₁
  -- on the generators of dimension `n`
  have gens (x : (cat c G).carrier) (hx : Gen c G gen x) (hd : (cat c G).dim x = n) :
      F'.toFun ⟨x, Nat.lt_succ_of_le (Nat.le_of_eq hd)⟩ = φ.val x hx hd := by
    have hx' : (cat c G).dim x < n + 1 := Nat.lt_succ_of_le (Nat.le_of_eq hd)
    have h₂ := dF' x hx'
    have h₃ := φ.dim_val x hx hd
    refine intoCh_injective (n := n + 1) (by omega) (by omega) ((val x hx').trans ?_)
    rcases hx with ⟨a, ha, rfl⟩ | ⟨m, σ, g, hg, h, rfl⟩
    · have da : U.dim a = n := ((inn c G).dim_map a).symm.trans hd
      exact (extension_inn φ K.toCh hH a).trans
        ((toCh_of_lt K (Nat.lt_succ_of_le (Nat.le_of_eq da))).trans
          (congrArg (intoCh E (n + 1)).toFun (hK.gens a ha da)))
    · exact extension_cell φ K.toCh hH σ hg h hd
  exact ⟨F', ⟨old, gens⟩, fun _ h => extends_unique φ hU h ⟨old, gens⟩⟩

end Cells

end NUCat

end HenryConjecture641.Lib
