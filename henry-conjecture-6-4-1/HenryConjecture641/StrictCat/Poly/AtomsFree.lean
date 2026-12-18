/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.Poly.Dim
public import HenryConjecture641.StrictCat.Sub

/-!
# `νK` is free on its atoms, one dimension at a time

Let `K` be a complex with a unital, strongly loop-free basis. A functor on the arrows of `νK` of
dimension below `n`, together with a value for the atom of every basis element of dimension `n`
whose ends fit, extends in exactly one way to the arrows of dimension at most `n`
(`DirCx.existsUnique_below`). This is the form of freeness that a polygraph asks for: S. Henry,
arXiv:1807.02627, 2.2.4, for categories without identities.

The mathematics is R. Steiner's, *Omega-categories and chain complexes*, arXiv:math/0403237,
Theorems 5.6, 5.7 and 6.1. The way there: the arrows of dimension at most `n` are the arrows of the
part of `K` up to dimension `n` (`DirCx.skel`, `DirCx.skelHom`), and for that part
`DirCx.exists_functor` gives the functor from its values on the atoms.
-/

set_option autoImplicit false

@[expose] public section

namespace HenryConjecture641.Lib

namespace DirCx

variable {K L : DirCx}

/-! ## Ends and dimension in `νK` -/

theorem nu_bd (hK : K.Good) (e : Bool) (k : ℕ) (x : K.Cell) :
    (K.nu hK).str.bd e k x = x.cut e k :=
  match e with
  | false => rfl
  | true => rfl

theorem dim_atom (hK : K.Good) (b : K.B) : (K.nu hK).dim (atom hK b) = K.dim b :=
  NUCat.dim_eq_iff.2 (isAtom_atom hK b).hasDim

/-- Above its dimension an arrow is zero. -/
theorem zero_above (hK : K.Good) {n : ℕ} {x : K.Cell} (hx : (K.nu hK).dim x ≤ n) (e : Bool)
    {a : K.B} (ha : n < K.dim a) : x.x e a = 0 :=
  (hasDim_iff.1 ((K.nu hK).hasDim_dim x)).1 e a (Nat.lt_of_le_of_lt hx ha)

/-- Two functors, each on the arrows below some dimension, that agree on the atoms agree wherever
both are defined. -/
theorem below_agree (hK : K.Good) {m m' : ℕ} {E : NUCat.{0}}
    (f : NUCat.Hom ((K.nu hK).below m) E) (g : NUCat.Hom ((K.nu hK).below m') E)
    (h : ∀ b (hb : (K.nu hK).dim (atom hK b) < m) (hb' : (K.nu hK).dim (atom hK b) < m'),
      f.toFun ⟨atom hK b, hb⟩ = g.toFun ⟨atom hK b, hb'⟩) (x : K.Cell) :
    ∀ (hx : (K.nu hK).dim x < m) (hx' : (K.nu hK).dim x < m'),
      f.toFun ⟨x, hx⟩ = g.toFun ⟨x, hx'⟩ := by
  induction gen_atoms hK x with
  | gen b => exact h b
  | @comp k y z x h' _ _ ih ih' =>
    obtain ⟨a, rfl⟩ := h'
    intro hx hx'
    have hd : (K.nu hK).dim (K.cat.comp k y z a) =
        max ((K.nu hK).dim y) ((K.nu hK).dim z) := (K.nu hK).dim_comp k y z a
    have hy : (K.nu hK).dim y < m := by omega
    have hz : (K.nu hK).dim z < m := by omega
    have hy' : (K.nu hK).dim y < m' := by omega
    have hz' : (K.nu hK).dim z < m' := by omega
    have h₁ : ((K.nu hK).below m).str.tgt k ⟨y, hy⟩ = ((K.nu hK).below m).str.src k ⟨z, hz⟩ :=
      Subtype.ext a
    have h₂ : ((K.nu hK).below m').str.tgt k ⟨y, hy'⟩ =
        ((K.nu hK).below m').str.src k ⟨z, hz'⟩ := Subtype.ext a
    obtain ⟨a₁, e₁⟩ := f.map_comp k ⟨y, hy⟩ ⟨z, hz⟩ h₁
    obtain ⟨a₂, e₂⟩ := g.map_comp k ⟨y, hy'⟩ ⟨z, hz'⟩ h₂
    exact e₁.trans ((InfCat.comp_congr (ih hy hy') (ih' hz hz') a₁ a₂).trans e₂.symm)

/-! ## The part up to a dimension -/

theorem closed_le (K : DirCx) (n : ℕ) : K.Closed fun b => K.dim b ≤ n := fun e b a hb h => by
  have h₁ := K.bd_dim e b a h
  have h₂ : K.dim b ≤ n := hb
  exact (by omega : K.dim a ≤ n)

/-- The part of `K` up to dimension `n`. -/
abbrev skel (K : DirCx) (n : ℕ) : DirCx := K.sub (fun b => K.dim b ≤ n) (K.closed_le n)

/-- The part up to dimension `n`, as an inclusion. -/
abbrev skelIncl (K : DirCx) (n : ℕ) : Incl (K.skel n) K := subIncl (K.closed_le n)

theorem skel_good (hK : K.Good) (n : ℕ) : (K.skel n).Good := sub_good (K.closed_le n) hK

/-- An arrow of dimension at most `n`, as an arrow of the part up to dimension `n`. -/
def toSkel (hK : K.Good) (n : ℕ) (x : ((K.nu hK).below (n + 1)).carrier) : (K.skel n).Cell :=
  restrict (K.closed_le n) x.1 fun e _ ha =>
    zero_above hK (Nat.le_of_lt_succ x.2) e (not_le.1 ha)

theorem push_toSkel (hK : K.Good) (n : ℕ) (x : ((K.nu hK).below (n + 1)).carrier) :
    (K.skelIncl n).push (toSkel hK n x) = x.1 := by
  refine cell_eq fun e b => ?_
  by_cases hb : K.dim b ≤ n
  · exact (K.skelIncl n).push_f (toSkel hK n x) e ⟨b, hb⟩
  · have hb' : b ∉ Set.range (K.skelIncl n).toFun := fun h =>
      hb ((mem_range_subIncl (K.closed_le n)).1 h)
    refine ((K.skelIncl n).push_out (toSkel hK n x) e hb').trans ?_
    exact (zero_above hK (Nat.le_of_lt_succ x.2) e (not_le.1 hb)).symm

theorem toSkel_cut (hK : K.Good) (n : ℕ) (s : Bool) (k : ℕ)
    (x y : ((K.nu hK).below (n + 1)).carrier) (h : y.1 = Cell.cut s k x.1) :
    toSkel hK n y = (toSkel hK n x).cut s k := by
  refine (K.skelIncl n).push_injective ((push_toSkel hK n y).trans (h.trans ?_))
  exact (((K.skelIncl n).toCh.push_cut s k _).trans
    (congrArg (Cell.cut s k) (push_toSkel hK n x))).symm

theorem toSkel_comp (hK : K.Good) (n k : ℕ) (x y : ((K.nu hK).below (n + 1)).carrier)
    (h : ((K.nu hK).below (n + 1)).str.tgt k x = ((K.nu hK).below (n + 1)).str.src k y) :
    ∃ h', toSkel hK n (((K.nu hK).below (n + 1)).str.comp k x y h) =
      (toSkel hK n x).comp k (toSkel hK n y) h' := by
  have h₁ := toSkel_cut hK n true k x (((K.nu hK).below (n + 1)).str.tgt k x) rfl
  have h₂ := toSkel_cut hK n false k y (((K.nu hK).below (n + 1)).str.src k y) rfl
  have h' : (toSkel hK n x).cut true k = (toSkel hK n y).cut false k :=
    h₁.symm.trans ((congrArg (toSkel hK n) h).trans h₂)
  obtain ⟨a, e⟩ := (K.skelIncl n).toCh.push_comp k _ _ h'
  refine ⟨h', (K.skelIncl n).push_injective ((push_toSkel hK n _).trans (Eq.trans ?_ e.symm))⟩
  exact InfCat.comp_congr (C := K.cat) (push_toSkel hK n x).symm (push_toSkel hK n y).symm
    (congrArg Subtype.val h) a

/-- The arrows of dimension at most `n` are arrows of the part up to dimension `n`. -/
def skelHom (hK : K.Good) (n : ℕ) :
    NUCat.Hom ((K.nu hK).below (n + 1)) ((K.skel n).nu (skel_good hK n)) where
  toFun := toSkel hK n
  map_src k x := toSkel_cut hK n false k x (((K.nu hK).below (n + 1)).str.src k x) rfl
  map_tgt k x := toSkel_cut hK n true k x (((K.nu hK).below (n + 1)).str.tgt k x) rfl
  map_comp k x y h := toSkel_comp hK n k x y h
  map_dim m x hx :=
    (NUCat.Hom.hasDim_iff ((K.skelIncl n).functor (skel_good hK n) hK)).1
      (Eq.mpr (congrArg (K.cat.HasDim m) (push_toSkel hK n x))
        (NUCat.below_hasDim.1 hx))

theorem toSkel_atom (hK : K.Good) (n : ℕ) (b : K.B) (h : (K.nu hK).dim (atom hK b) < n + 1)
    (hb : K.dim b ≤ n) : toSkel hK n ⟨atom hK b, h⟩ = atom (skel_good hK n) ⟨b, hb⟩ :=
  (K.skelIncl n).push_injective ((push_toSkel hK n _).trans
    ((K.skelIncl n).functor_atom (skel_good hK n) hK ⟨b, hb⟩).symm)

/-! ## Functors on a part with elements up to dimension `n` -/

section Part

variable (i : Incl L K) (hL : L.Good) (hK : K.Good) {n : ℕ} {E : NUCat.{0}}
  (F : NUCat.Hom ((K.nu hK).below n) E)

/-- An arrow of `νL` of dimension below `n` and its value under `F` are built from the pairs over
the atoms. -/
theorem gen_below {γ : L.B → E.carrier}
    (hγ : ∀ a (h : (K.nu hK).dim (atom hK (i.toFun a)) < n),
      γ a = F.toFun ⟨atom hK (i.toFun a), h⟩) (y : L.Cell) :
    ∀ hy : (K.nu hK).dim (i.push y) < n,
      (L.cat.prod E.str).Gen (graph hL γ) (y, F.toFun ⟨i.push y, hy⟩) := by
  induction gen_atoms hL y with
  | gen a =>
    intro hy
    have e : i.push (atom hL a) = atom hK (i.toFun a) := i.functor_atom hL hK a
    have hy' : (K.nu hK).dim (atom hK (i.toFun a)) < n :=
      Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg (K.nu hK).dim e.symm)) hy
    have e' : (⟨i.push (atom hL a), hy⟩ : ((K.nu hK).below n).carrier) =
        ⟨atom hK (i.toFun a), hy'⟩ := Subtype.ext e
    have h : (atom hL a, F.toFun ⟨i.push (atom hL a), hy⟩) = graph hL γ a :=
      Prod.ext rfl ((congrArg F.toFun e').trans (hγ a hy').symm)
    rw [h]
    exact .gen a
  | @comp k y z x h _ _ ih ih' =>
    obtain ⟨a, rfl⟩ := h
    intro hx
    obtain ⟨a₁, e₁⟩ := i.toCh.push_comp k y z a
    have hd : (K.nu hK).dim (i.push (L.cat.comp k y z a)) =
        max ((K.nu hK).dim (i.push y)) ((K.nu hK).dim (i.push z)) :=
      (congrArg (K.nu hK).dim e₁).trans ((K.nu hK).dim_comp k (i.push y) (i.push z) a₁)
    have hy : (K.nu hK).dim (i.push y) < n := by omega
    have hz : (K.nu hK).dim (i.push z) < n := by omega
    have h₁ : ((K.nu hK).below n).str.tgt k ⟨i.push y, hy⟩ =
        ((K.nu hK).below n).str.src k ⟨i.push z, hz⟩ := Subtype.ext a₁
    have e₂ : ((K.nu hK).below n).str.comp k ⟨i.push y, hy⟩ ⟨i.push z, hz⟩ h₁ =
        ⟨i.push (L.cat.comp k y z a), hx⟩ := Subtype.ext e₁.symm
    obtain ⟨a₃, e₃⟩ := F.map_comp k ⟨i.push y, hy⟩ ⟨i.push z, hz⟩ h₁
    refine .comp (n := k) ?_ (ih hy) (ih' hz)
    exact InfCat.prod_is_iff.2 ⟨⟨a, rfl⟩, ⟨a₃, e₃.symm.trans (congrArg F.toFun e₂)⟩⟩

/-- The ends of the chosen values are built in the way in which the ends of the atoms are built. -/
theorem gen_ends (hn : ∀ a, K.dim (i.toFun a) ≤ n) {γ : L.B → E.carrier}
    (hlow : ∀ a (h : (K.nu hK).dim (atom hK (i.toFun a)) < n),
      γ a = F.toFun ⟨atom hK (i.toFun a), h⟩)
    (htop : ∀ a e m (y : ((K.nu hK).below n).carrier), K.dim (i.toFun a) = n → n = m + 1 →
      y.1 = (atom hK (i.toFun a)).cut e m → E.str.bd e m (γ a) = F.toFun y)
    (a : L.B) (e : Bool) (k : ℕ) (hk : k < L.dim a) :
    (L.cat.prod E.str).Gen (graph hL γ) ((atom hL a).cut e k, E.str.bd e k (γ a)) := by
  have hd := dim_atom hK (i.toFun a)
  have hi := i.dim_eq a
  have ey : i.push ((atom hL a).cut e k) = (atom hK (i.toFun a)).cut e k :=
    (i.toCh.push_cut e k _).trans (congrArg (Cell.cut e k) (i.functor_atom hL hK a))
  have hc (j : ℕ) : (K.nu hK).dim ((atom hK (i.toFun a)).cut e j) =
      min j ((K.nu hK).dim (atom hK (i.toFun a))) :=
    (congrArg (K.nu hK).dim (nu_bd hK e j _)).symm.trans ((K.nu hK).dim_bd e j _)
  have hy : (K.nu hK).dim (i.push ((atom hL a).cut e k)) < n := by
    have h₁ := congrArg (K.nu hK).dim ey
    have h₂ := hc k
    have h₃ := hn a
    omega
  have h₁ := gen_below i hL hK F hlow _ hy
  have h₂ : F.toFun ⟨i.push ((atom hL a).cut e k), hy⟩ = E.str.bd e k (γ a) := by
    rcases Nat.lt_or_eq_of_le (hn a) with h | h
    · -- the value comes from `F`
      have h' : (K.nu hK).dim (atom hK (i.toFun a)) < n := by omega
      have h₃ : (⟨i.push ((atom hL a).cut e k), hy⟩ : ((K.nu hK).below n).carrier) =
          ((K.nu hK).below n).str.bd e k ⟨atom hK (i.toFun a), h'⟩ :=
        Subtype.ext (ey.trans (((K.nu hK).below_bd e k ⟨atom hK (i.toFun a), h'⟩).trans
          (nu_bd hK e k _)).symm)
      exact (congrArg F.toFun h₃).trans
        ((F.map_bd e k _).trans (congrArg (E.str.bd e k) (hlow a h').symm))
    · -- the value is a new one, and its ends in dimension `n - 1` come from `F`
      obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hz : (K.nu hK).dim ((atom hK (i.toFun a)).cut e m) < n := by
        have h₃ := hc m
        omega
      have hkm : k ≤ m := by omega
      have h₃ : (⟨i.push ((atom hL a).cut e k), hy⟩ : ((K.nu hK).below n).carrier) =
          ((K.nu hK).below n).str.bd e k ⟨(atom hK (i.toFun a)).cut e m, hz⟩ :=
        Subtype.ext (ey.trans
          ((((K.nu hK).below_bd e k ⟨(atom hK (i.toFun a)).cut e m, hz⟩).trans
            (nu_bd hK e k _)).trans (cut_cut_le _ hkm)).symm)
      have h₄ := htop a e m ⟨(atom hK (i.toFun a)).cut e m, hz⟩ h hm rfl
      exact (congrArg F.toFun h₃).trans ((F.map_bd e k _).trans
        ((congrArg (E.str.bd e k) h₄.symm).trans (E.str.bd_bd_self e _ hkm)))
  rw [h₂] at h₁
  exact h₁

/-- The functor on `νL` with the values of `F` on the atoms below dimension `n` and the values `v`
on those of dimension `n`. -/
theorem exists_functor_part (hn : ∀ a, K.dim (i.toFun a) ≤ n)
    (v : ∀ a, K.dim (i.toFun a) = n → E.carrier) (hv : ∀ a h, E.str.HasDim n (v a h))
    (hF : ∀ a h e m (y : ((K.nu hK).below n).carrier), n = m + 1 →
      y.1 = (atom hK (i.toFun a)).cut e m → E.str.bd e m (v a h) = F.toFun y) :
    ∃ φ : NUCat.Hom (L.nu hL) E, (∀ a h, φ.toFun (atom hL a) = v a h) ∧
      ∀ a (h : (K.nu hK).dim (atom hK (i.toFun a)) < n),
        φ.toFun (atom hL a) = F.toFun ⟨atom hK (i.toFun a), h⟩ := by
  have key : ∀ a, ∃ c, (∀ h, c = v a h) ∧
      ∀ h : (K.nu hK).dim (atom hK (i.toFun a)) < n,
        c = F.toFun ⟨atom hK (i.toFun a), h⟩ := by
    intro a
    have hd := dim_atom hK (i.toFun a)
    by_cases h : K.dim (i.toFun a) = n
    · exact ⟨v a h, fun _ => rfl, fun h' => absurd h' (by omega)⟩
    · have ha := hn a
      have h' : (K.nu hK).dim (atom hK (i.toFun a)) < n := by omega
      exact ⟨F.toFun ⟨atom hK (i.toFun a), h'⟩, fun h'' => absurd h'' h, fun _ => rfl⟩
  choose γ h₁ h₂ using key
  have hdim : ∀ a, E.str.HasDim (L.dim a) (γ a) := by
    intro a
    have hd := dim_atom hK (i.toFun a)
    have hi := i.dim_eq a
    by_cases h : K.dim (i.toFun a) = n
    · rw [h₁ a h, hi.symm.trans h]
      exact hv a h
    · have ha := hn a
      have h' : (K.nu hK).dim (atom hK (i.toFun a)) < n := by omega
      rw [h₂ a h']
      exact F.map_dim _ _ (NUCat.below_hasDim.2 (NUCat.dim_eq_iff.1 (hd.trans hi)))
  have hb := gen_ends i hL hK F hn h₂ fun a e m y h hm hy =>
    (congrArg (E.str.bd e m) (h₁ a h)).trans (hF a h e m y hm hy)
  obtain ⟨φ, hφ⟩ := exists_functor hL hdim (fun a k hk => hb a false k hk)
    fun a k hk => hb a true k hk
  exact ⟨φ, fun a h => (hφ a).trans (h₁ a h), fun a h => (hφ a).trans (h₂ a h)⟩

end Part

/-! ## The theorem -/

/-- **`νK` is free on its atoms, one dimension at a time.** Given are a functor `F` on the arrows
of dimension below `n` and for every basis element of dimension `n` an arrow of dimension `n` whose
ends in dimension `n - 1` are the images of the ends of the atom. Then there is exactly one functor
on the arrows of dimension below `n + 1` that extends `F` and has the given values on the atoms. -/
theorem existsUnique_below (hK : K.Good) (n : ℕ) {E : NUCat.{0}}
    (F : NUCat.Hom ((K.nu hK).below n) E) (v : ∀ b, K.dim b = n → E.carrier)
    (hv : ∀ b h, E.str.HasDim n (v b h))
    (hF : ∀ b h e m (y : ((K.nu hK).below n).carrier), n = m + 1 →
      y.1 = (K.nu hK).str.bd e m (atom hK b) → E.str.bd e m (v b h) = F.toFun y) :
    ∃! G : NUCat.Hom ((K.nu hK).below (n + 1)) E,
      (∀ (x : K.Cell) (h : (K.nu hK).dim x < n + 1) (h' : (K.nu hK).dim x < n),
        G.toFun ⟨x, h⟩ = F.toFun ⟨x, h'⟩) ∧
      ∀ b (h : K.dim b = n) (h' : (K.nu hK).dim (atom hK b) < n + 1),
        G.toFun ⟨atom hK b, h'⟩ = v b h := by
  obtain ⟨φ, h₁, h₂⟩ := exists_functor_part (K.skelIncl n) (skel_good hK n) hK F (fun a => a.2)
    (fun a h => v a.1 h) (fun a h => hv a.1 h)
    fun a h e m y hm hy => hF a.1 h e m y hm (hy.trans (nu_bd hK e m _).symm)
  have h₃ : ∀ b (h : (K.nu hK).dim (atom hK b) < n + 1) (h' : (K.nu hK).dim (atom hK b) < n),
      ((skelHom hK n).comp φ).toFun ⟨atom hK b, h⟩ = F.toFun ⟨atom hK b, h'⟩ := by
    intro b h h'
    have hd := dim_atom hK b
    have hb : K.dim b ≤ n := by omega
    exact (congrArg φ.toFun (toSkel_atom hK n b h hb)).trans (h₂ ⟨b, hb⟩ h')
  have h₄ : ∀ b (h : K.dim b = n) (h' : (K.nu hK).dim (atom hK b) < n + 1),
      ((skelHom hK n).comp φ).toFun ⟨atom hK b, h'⟩ = v b h := fun b h h' =>
    (congrArg φ.toFun (toSkel_atom hK n b h' (Nat.le_of_eq h))).trans
      (h₁ ⟨b, Nat.le_of_eq h⟩ h)
  refine ⟨(skelHom hK n).comp φ, ⟨below_agree hK _ F h₃, h₄⟩, ?_⟩
  rintro G ⟨h₅, h₆⟩
  refine NUCat.Hom.ext (funext fun x => ?_)
  refine below_agree hK G ((skelHom hK n).comp φ) (fun b h h' => ?_) x.1 x.2 x.2
  have hd := dim_atom hK b
  by_cases hb : K.dim b = n
  · exact (h₆ b hb h).trans (h₄ b hb h').symm
  · have hb' : (K.nu hK).dim (atom hK b) < n := by omega
    exact (h₅ _ h hb').trans (h₃ b h' hb').symm

end DirCx

end HenryConjecture641.Lib
