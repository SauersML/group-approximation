/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.Poly.Chaotic

/-!
# `Ch E n`: the arrows of `E` below `n`, and every filler from `n` on

`NUCat.Ch E n` is the terminal category for `n = 0` and `chaotic E (n - 1)` otherwise. So the
statements of `Chaotic.lean` hold for every `n`:

* `NUCat.Hom.toCh`: a functor on the arrows below `n` gives a functor to `Ch E n`, and every functor
  to `Ch E n` arises from exactly one (`NUCat.toCh_injective`, `NUCat.exists_toCh`).
* `NUCat.exists_fills_ch`: every sphere for a cell of dimension at least `n` has exactly one filler.
* `NUCat.res E n : Ch E (n + 1) → Ch E n` is a bijection on the arrows below `n`.
* `NUCat.toCh_eq_res_iff`: when two arrows have the same image in `Ch E n`.

This is a standard construction (coskeleta), for the categories of S. Henry, arXiv:1711.00744, A.5.
-/

set_option autoImplicit false

@[expose] public section

namespace HenryConjecture641.Lib

universe u

namespace NUCat

/-! ## The terminal category in every universe -/

/-- One arrow, with all operations. -/
def unitStr : InfCat PUnit.{u + 1} where
  src _ x := x
  tgt _ x := x
  comp _ x _ _ := x
  exists_dim _ := ⟨0, rfl, rfl⟩
  src_src_lt _ _ := rfl
  src_tgt_lt _ _ := rfl
  tgt_src_lt _ _ := rfl
  tgt_tgt_lt _ _ := rfl
  src_src_ge _ _ := rfl
  src_tgt_ge _ _ := rfl
  tgt_src_ge _ _ := rfl
  tgt_tgt_ge _ _ := rfl
  src_comp_self _ _ _ := rfl
  comp_tgt_self _ _ _ := rfl
  src_comp _ _ _ _ := rfl
  tgt_comp _ _ _ _ := rfl
  src_comp_gt _ _ _ _ := ⟨rfl, rfl⟩
  tgt_comp_gt _ _ _ _ := ⟨rfl, rfl⟩
  assoc _ _ _ _ _ _ := ⟨rfl, rfl, rfl⟩
  assoc' _ _ _ _ _ _ := ⟨rfl, rfl, rfl⟩
  interchange _ _ _ _ _ _ _ _ := ⟨rfl, rfl, rfl, rfl⟩

theorem terminalStr_isDim : (one.str.prod unitStr.{u}).IsDim Prod.fst where
  src _ _ := rfl
  tgt _ _ := rfl
  comp _ _ _ _ := rfl
  src_top x := Prod.ext (Nat.min_self x.1) rfl

/-- One arrow in each dimension. -/
def terminal : NUCat.{u} where
  carrier := Nat × PUnit.{u + 1}
  str := one.str.prod unitStr
  nonUnital := terminalStr_isDim.nonUnital

/-- The arrow of dimension `m`. -/
def terminalArrow (m : Nat) : terminal.{u}.carrier := (m, PUnit.unit)

theorem terminal_dim (x : terminal.{u}.carrier) : terminal.{u}.dim x = x.1 :=
  dim_eq_iff.2 (terminalStr_isDim.hasDim_iff.2 rfl)

theorem terminal_ext {x y : terminal.{u}.carrier} (h : terminal.{u}.dim x = terminal.{u}.dim y) :
    x = y :=
  Prod.ext ((terminal_dim x).symm.trans (h.trans (terminal_dim y))) rfl

theorem dim_terminalArrow (m : Nat) : terminal.{u}.dim (terminalArrow m) = m :=
  terminal_dim (terminalArrow m)

variable {C D E : NUCat.{u}} {n m : Nat}

theorem terminal_hom_ext (f g : Hom C terminal) : f = g :=
  Hom.ext (funext fun x => terminal_ext ((f.dim_map x).trans (g.dim_map x).symm))

variable (C) in
/-- The functor to the terminal category: the dimension. -/
noncomputable def toTerminal : Hom C terminal :=
  Hom.ofBd (fun x => terminalArrow (C.dim x))
    (fun e k x => terminal_ext (by
      have h₁ := dim_terminalArrow.{u} (C.dim (C.str.bd e k x))
      have h₂ := C.dim_bd e k x
      have h₃ := terminal.{u}.dim_bd e k (terminalArrow (C.dim x))
      have h₄ := dim_terminalArrow.{u} (C.dim x)
      omega))
    (fun k x y h h' => terminal_ext (by
      have h₁ := dim_terminalArrow.{u} (C.dim (C.str.comp k x y h))
      have h₂ := C.dim_comp k x y h
      have h₃ := terminal.{u}.dim_comp k _ _ h'
      have h₄ := dim_terminalArrow.{u} (C.dim x)
      have h₅ := dim_terminalArrow.{u} (C.dim y)
      omega))
    (fun x => dim_terminalArrow (C.dim x))

theorem exists_fills_terminal (σ : terminal.{u}.Sphere m) :
    ∃ x, terminal.{u}.Fills m σ x ∧ ∀ y, terminal.{u}.Fills m σ y → y = x := by
  have d := dim_terminalArrow.{u} m
  refine ⟨terminalArrow m, ?_, fun y hy => terminal_ext ((dim_eq_iff.2 hy.hasDim).trans d.symm)⟩
  cases m with
  | zero => exact dim_eq_iff.1 d
  | succ m =>
    have d₁ := dim_eq_iff.2 σ.2.1
    have d₂ := dim_eq_iff.2 σ.2.2.1
    have h₁ := terminal.{u}.dim_bd false m (terminalArrow (m + 1))
    have h₂ := terminal.{u}.dim_bd true m (terminalArrow (m + 1))
    exact ⟨dim_eq_iff.1 d, terminal_ext (h₁.trans (by omega)), terminal_ext (h₂.trans (by omega))⟩

/-! ## Two more facts on `chaotic` -/

/-- The arrows of `chaotic E n` up to dimension `n` come from `E`. -/
theorem exists_intoChaotic {w : (chaotic E n).carrier} (hw : (chaotic E n).dim w ≤ n) :
    ∃ x, (intoChaotic E n).toFun x = w := by
  have h₀ := chaotic_dim w
  have h : w.1.1 ≤ n := by omega
  refine ⟨w.1.2.side false, chaotic_ext ?_ fun e => ?_⟩
  · have h₁ : E.dim (w.1.2.side false) = min n w.1.1 := w.2.1 false
    change E.dim (w.1.2.side false) = w.1.1
    omega
  · exact (E.bd_of_le e (w.1.2.dim_le false)).trans (w.2.2 h false e)

/-- Up to dimension `n` the functor `F.toChaotic` is `F`. -/
theorem toChaotic_of_lt (F : Hom (C.below (n + 1)) E) {x : C.carrier} (hx : C.dim x < n + 1) :
    F.toChaotic.toFun x = (intoChaotic E n).toFun (F.toFun ⟨x, hx⟩) := by
  have h (e : Bool) : C.lowEnd n e x = ⟨x, hx⟩ :=
    Subtype.ext (C.bd_of_le e (Nat.le_of_lt_succ hx))
  have hd : E.dim (F.toFun ⟨x, hx⟩) = C.dim x := (F.dim_map _).trans (C.below_dim _)
  have hle : E.dim (F.toFun ⟨x, hx⟩) ≤ n := by omega
  refine chaotic_ext hd.symm fun e => ?_
  exact (congrArg F.toFun (h e)).trans (E.bd_of_le e hle).symm

/-! ## `Ch E n` -/

/-- The arrows of `E` below `n`, and every filler from dimension `n` on. -/
def Ch (E : NUCat.{u}) : Nat → NUCat.{u}
  | 0 => terminal
  | n + 1 => chaotic E n

/-- The functor from a category without arrows. -/
def ofNothing (no : C.carrier → False) : Hom C E where
  toFun x := (no x).elim
  map_src _ x := (no x).elim
  map_tgt _ x := (no x).elim
  map_comp _ x := (no x).elim
  map_dim _ x := (no x).elim

/-- A functor on the arrows below `n` as a functor to `Ch E n`. -/
noncomputable def Hom.toCh {n : Nat} (F : Hom (C.below n) E) : Hom C (Ch E n) :=
  match n, F with
  | 0, _ => toTerminal C
  | _ + 1, F => F.toChaotic

variable (E n) in
/-- The functor from `E`. It is injective on the arrows below `n`. -/
noncomputable def intoCh : Hom E (Ch E n) := (E.belowι n).toCh

/-- Below `n` the functor `F.toCh` is `F`. -/
theorem toCh_of_lt (F : Hom (C.below n) E) {x : C.carrier} (hx : C.dim x < n) :
    F.toCh.toFun x = (intoCh E n).toFun (F.toFun ⟨x, hx⟩) := by
  cases n with
  | zero => exact absurd hx (Nat.not_lt_zero _)
  | succ n => exact toChaotic_of_lt F hx

/-- Functors to `Ch E n` are equal if they agree below `n`. -/
theorem ch_hom_ext {f g : Hom C (Ch E n)} (h : ∀ x, C.dim x < n → f.toFun x = g.toFun x) :
    f = g := by
  cases n with
  | zero => exact terminal_hom_ext f g
  | succ n =>
    exact chaotic_hom_ext (C := C) (E := E) (n := n) (f := f) (g := g) fun x hx =>
      congrArg (fun z : (chaotic E n).carrier => z.1.2.side false) (h x (Nat.lt_succ_of_le hx))

theorem intoCh_injective {x y : E.carrier} (hx : E.dim x < n) (hy : E.dim y < n)
    (h : (intoCh E n).toFun x = (intoCh E n).toFun y) : x = y := by
  cases n with
  | zero => exact absurd hx (Nat.not_lt_zero _)
  | succ n => exact toChaotic_injective (Nat.le_of_lt_succ hx) (Nat.le_of_lt_succ hy) h

/-- The arrows of `Ch E n` below `n` come from `E`. -/
theorem exists_intoCh {w : (Ch E n).carrier} (hw : (Ch E n).dim w < n) :
    ∃ x, (intoCh E n).toFun x = w := by
  cases n with
  | zero => exact absurd hw (Nat.not_lt_zero _)
  | succ n => exact exists_intoChaotic (E := E) (n := n) (Nat.le_of_lt_succ hw)

theorem toCh_injective {F G : Hom (C.below n) E} (h : F.toCh = G.toCh) : F = G := by
  refine Hom.ext (funext fun x => ?_)
  have hF : E.dim (F.toFun x) < n :=
    Nat.lt_of_le_of_lt (Nat.le_of_eq ((F.dim_map x).trans (C.below_dim x))) x.2
  have hG : E.dim (G.toFun x) < n :=
    Nat.lt_of_le_of_lt (Nat.le_of_eq ((G.dim_map x).trans (C.below_dim x))) x.2
  exact intoCh_injective hF hG ((toCh_of_lt F x.2).symm.trans
    ((congrArg (fun f : Hom C (Ch E n) => f.toFun x.1) h).trans (toCh_of_lt G x.2)))

/-- Every functor to `Ch E n` comes from a functor on the arrows below `n`. -/
theorem exists_toCh (f : Hom C (Ch E n)) : ∃ F : Hom (C.below n) E, F.toCh = f := by
  cases n with
  | zero => exact ⟨ofNothing fun x => Nat.not_lt_zero _ x.2, terminal_hom_ext _ _⟩
  | succ n =>
    exact ⟨Hom.ofChaotic (C := C) (E := E) (n := n) f,
      toChaotic_ofChaotic (C := C) (E := E) (n := n) f⟩

/-- `toCh` is compatible with functors `C → D`. -/
theorem toCh_comp (f : Hom C D) (F : Hom (D.below n) E) :
    ((f.below n).comp F).toCh = f.comp F.toCh :=
  ch_hom_ext fun x hx => by
    have hx' : D.dim (f.toFun x) < n := Nat.lt_of_le_of_lt (Nat.le_of_eq (f.dim_map x)) hx
    exact (toCh_of_lt ((f.below n).comp F) hx).trans (toCh_of_lt F hx').symm

/-! ### Fillers -/

/-- **Every sphere for a cell of dimension at least `n` in `Ch E n` has exactly one filler.** -/
theorem exists_fills_ch (hm : n ≤ m) (σ : (Ch E n).Sphere m) :
    ∃ x, (Ch E n).Fills m σ x ∧ ∀ y, (Ch E n).Fills m σ y → y = x := by
  cases n with
  | zero => exact exists_fills_terminal σ
  | succ n =>
    cases m with
    | zero => exact absurd hm (Nat.not_succ_le_zero n)
    | succ m => exact exists_fills_chaotic (E := E) (n := n) (Nat.le_of_succ_le_succ hm) σ

theorem fills_ch_unique (hm : n ≤ m) {σ : (Ch E n).Sphere m} {x y : (Ch E n).carrier}
    (hx : (Ch E n).Fills m σ x) (hy : (Ch E n).Fills m σ y) : x = y := by
  obtain ⟨_, -, h⟩ := exists_fills_ch hm σ
  exact (h x hx).trans (h y hy).symm

/-- Parallel arrows of dimension at least `n` are equal. -/
theorem eq_of_parallel_ch (hm : n ≤ m) {x y : (Ch E n).carrier} (h : (Ch E n).Parallel m x y) :
    x = y := by
  obtain ⟨_, hx, hy⟩ := parallel_iff.1 h
  exact fills_ch_unique hm hx hy

/-! ### The restriction to a smaller number -/

variable (E n)

/-- The arrows of `Ch E (n + 1)` below `n + 1`, as arrows of `E`. -/
def lowPart : Hom ((Ch E (n + 1)).below (n + 1)) E := (Hom.id (chaotic E n)).ofChaotic

/-- The same for the arrows below `n`. -/
def lowPart' : Hom ((Ch E (n + 1)).below n) E :=
  ((Ch E (n + 1)).belowLE (Nat.le_succ n)).comp (lowPart E n)

/-- The functor that forgets the arrows of dimension `n` up to their ends. -/
noncomputable def res : Hom (Ch E (n + 1)) (Ch E n) := (lowPart' E n).toCh

variable {E n}

theorem lowPart_intoCh {x : E.carrier} (hx : E.dim x ≤ n)
    (h : (Ch E (n + 1)).dim ((intoCh E (n + 1)).toFun x) < n + 1) :
    (lowPart E n).toFun ⟨(intoCh E (n + 1)).toFun x, h⟩ = x :=
  E.src_of_le hx

theorem intoCh_comp_res : (intoCh E (n + 1)).comp (res E n) = intoCh E n :=
  ch_hom_ext fun x hx => by
    have h₁ := (intoCh E (n + 1)).dim_map x
    have h₂ : (Ch E (n + 1)).dim ((intoCh E (n + 1)).toFun x) < n := by omega
    exact (toCh_of_lt (lowPart' E n) h₂).trans
      (congrArg (intoCh E n).toFun (lowPart_intoCh (Nat.le_of_lt hx) (Nat.lt_succ_of_lt h₂)))

theorem res_intoCh (x : E.carrier) :
    (res E n).toFun ((intoCh E (n + 1)).toFun x) = (intoCh E n).toFun x :=
  congrFun (congrArg Hom.toFun intoCh_comp_res) x

theorem res_injective {x y : (Ch E (n + 1)).carrier} (hx : (Ch E (n + 1)).dim x < n)
    (hy : (Ch E (n + 1)).dim y < n) (h : (res E n).toFun x = (res E n).toFun y) : x = y := by
  obtain ⟨a, rfl⟩ := exists_intoCh (Nat.lt_succ_of_lt hx)
  obtain ⟨b, rfl⟩ := exists_intoCh (Nat.lt_succ_of_lt hy)
  have ha : E.dim a < n :=
    Nat.lt_of_le_of_lt (Nat.le_of_eq ((intoCh E (n + 1)).dim_map a).symm) hx
  have hb : E.dim b < n :=
    Nat.lt_of_le_of_lt (Nat.le_of_eq ((intoCh E (n + 1)).dim_map b).symm) hy
  exact congrArg (intoCh E (n + 1)).toFun (intoCh_injective (n := n) ha hb
    ((res_intoCh a).symm.trans (h.trans (res_intoCh b))))

/-! ### Arrows with the same image in `Ch E n` -/

/-- An arrow of `Ch E n` is determined by its dimension and its ends below `n`. -/
theorem ch_ext {x y : (Ch E n).carrier} (hd : (Ch E n).dim x = (Ch E n).dim y)
    (h : ∀ j, j < n → ∀ e, (Ch E n).str.bd e j x = (Ch E n).str.bd e j y) : x = y := by
  have key (m : Nat) : ∀ x y : (Ch E n).carrier, (Ch E n).dim x = m → (Ch E n).dim y = m →
      (∀ j, j < n → ∀ e, (Ch E n).str.bd e j x = (Ch E n).str.bd e j y) → x = y := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro x y hx hy h
      rcases Nat.lt_or_ge m n with l | l
      · exact ((Ch E n).bd_of_le false (Nat.le_of_eq hx)).symm.trans
          ((h m l false).trans ((Ch E n).bd_of_le false (Nat.le_of_eq hy)))
      · have ends (j : Nat) (hj : j < m) (e : Bool) :
            (Ch E n).str.bd e j x = (Ch E n).str.bd e j y := by
          rcases Nat.lt_or_ge j n with l' | l'
          · exact h j l' e
          · have h₁ := (Ch E n).dim_bd e j x
            have h₂ := (Ch E n).dim_bd e j y
            exact ih j hj _ _ (by omega) (by omega) fun i hi e' =>
              ((Ch E n).str.bd_bd_lt e' e x (Nat.lt_of_lt_of_le hi l')).trans
                ((h i hi e').trans
                  ((Ch E n).str.bd_bd_lt e' e y (Nat.lt_of_lt_of_le hi l')).symm)
        exact eq_of_parallel_ch l ⟨dim_eq_iff.1 hx, dim_eq_iff.1 hy,
          fun j hj => ⟨ends j hj false, ends j hj true⟩⟩
  exact key _ x y hd rfl h

/-- `v` and `w` have the same image in `Ch E n` if and only if they have the same dimension and, for
all `j < n`, also for those from the dimension of `v` on, the ends of `w` in dimension `j` are the
images under `F` of the ends of `v`. -/
theorem toCh_eq_res_iff (F : Hom (C.below n) E) (v : C.carrier) (w : (Ch E (n + 1)).carrier) :
    F.toCh.toFun v = (res E n).toFun w ↔ C.dim v = (Ch E (n + 1)).dim w ∧
      ∀ j (hj : j < n) e, (Ch E (n + 1)).str.bd e j w =
        (intoCh E (n + 1)).toFun (F.toFun (C.lowBd hj e v)) := by
  -- the image of an end of `v`
  have hv (j : Nat) (hj : j < n) (e : Bool) : (Ch E n).str.bd e j (F.toCh.toFun v) =
      (res E n).toFun ((intoCh E (n + 1)).toFun (F.toFun (C.lowBd hj e v))) :=
    (F.toCh.map_bd e j v).symm.trans
      ((toCh_of_lt F (C.lowBd hj e v).2).trans (res_intoCh _).symm)
  constructor
  · intro h
    refine ⟨(F.toCh.dim_map v).symm.trans ((congrArg (Ch E n).dim h).trans ((res E n).dim_map w)),
      fun j hj e => ?_⟩
    have h₁ := (Ch E (n + 1)).dim_bd e j w
    have h₂ := (intoCh E (n + 1)).dim_map (F.toFun (C.lowBd hj e v))
    have h₃ := F.dim_map (C.lowBd hj e v)
    have h₄ := C.below_dim (C.lowBd hj e v)
    have h₅ : C.dim (C.lowBd hj e v).1 < n := (C.lowBd hj e v).2
    refine res_injective (by omega) (by omega) ?_
    exact ((res E n).map_bd e j w).trans
      ((congrArg ((Ch E n).str.bd e j) h).symm.trans (hv j hj e))
  · rintro ⟨hd, h⟩
    refine ch_ext ((F.toCh.dim_map v).trans (hd.trans ((res E n).dim_map w).symm)) fun j hj e => ?_
    exact (hv j hj e).trans
      ((congrArg (res E n).toFun (h j hj e)).symm.trans ((res E n).map_bd e j w))

end NUCat

end HenryConjecture641.Lib
