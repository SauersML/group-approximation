/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.Glob
public import HenryConjecture641.StrictCat.Maps

/-!
# Shapes cut out of one table of arrows

`ArrowTable D`: finitely many arrows of a category `D`, closed under sources and targets, with
marks. The mark of an arrow says how often each element of a common set `V` occurs in its source
half and in its target half; `V` stands for the cells of one big picture. `Comp k a b c` is a list
of composites `c = a #_k b` that hold in `D` and for the marks.

`Part`: a set of arrows of the table, closed under sources and targets, without loops, whose marks
are linearly independent in each dimension. It gives a shape `S.glob` and a functor `S.map` from it
to `D`. An arrow is *reached* from `S` if it is composed of arrows of `S` by composites of the list.

Main result (`Part.exists_chMap`): if all arrows of `S'` are reached from `S`, then there is a chain
map from the shape of `S'` to the shape of `S` that respects the marks and the functors to `D`.
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory

namespace HenryConjecture641.Lib

/-! ## Marks -/

section Marks

variable {V : Type} (vdim : V → ℕ)

/-- The marks of the source (`s = false`) or target (`s = true`) in direction `k`. -/
def cutMark (s : Bool) (k : ℕ) (m : Bool → V → ℕ) (e : Bool) (v : V) : ℕ :=
  if vdim v < k then m e v else if vdim v = k then m s v else 0

/-- The marks of a composite in direction `k`. -/
def compMark (k : ℕ) (m m' : Bool → V → ℕ) (e : Bool) (v : V) : ℕ :=
  if vdim v < k then m e v else if vdim v = k then (if e then m' true v else m false v)
    else m e v + m' e v

end Marks

/-- A finite table of marked arrows of `D`. -/
structure ArrowTable (D : NUCat.{0}) where
  A : Type
  [dec : DecidableEq A]
  dim : A → ℕ
  f : Bool → A → A
  dim_f : ∀ e a, 0 < dim a → dim (f e a) + 1 = dim a
  ff : ∀ e a, 1 < dim a → f e (f true a) = f e (f false a)
  val : A → D.carrier
  val_dim : ∀ a, D.str.HasDim (dim a) (val a)
  val_src : ∀ a, 0 < dim a → D.str.src (dim a - 1) (val a) = val (f false a)
  val_tgt : ∀ a, 0 < dim a → D.str.tgt (dim a - 1) (val a) = val (f true a)
  V : Type
  [finV : Fintype V]
  vdim : V → ℕ
  mark : A → Bool → V → ℕ
  mk_top : ∀ a v, vdim v = dim a → mark a false v = mark a true v
  mk_gt : ∀ a e v, dim a < vdim v → mark a e v = 0
  mk_lt : ∀ a e v, vdim v < dim a → mark a e v = mark (f e a) e v
  Comp : ℕ → A → A → A → Prop
  comp_val : ∀ k a b c, Comp k a b c → D.str.Is k (val a) (val b) (val c)
  comp_fit : ∀ k a b c, Comp k a b c → ∀ e v,
    cutMark vdim true k (mark a) e v = cutMark vdim false k (mark b) e v
  comp_mk : ∀ k a b c, Comp k a b c → ∀ e v, mark c e v = compMark vdim k (mark a) (mark b) e v

attribute [instance] ArrowTable.dec ArrowTable.finV

/-- A set of arrows of the table that is a shape. -/
structure Part {D : NUCat.{0}} (T : ArrowTable D) where
  S : Finset T.A
  closed : ∀ e a, a ∈ S → 0 < T.dim a → T.f e a ∈ S
  rk : T.A → ℕ
  rk_s : ∀ a ∈ S, 0 < T.dim a → rk (T.f false a) < rk a
  rk_t : ∀ a ∈ S, 0 < T.dim a → rk a < rk (T.f true a)
  dual : T.A → T.V → ℤ
  dual_dim : ∀ a ∈ S, ∀ v, T.vdim v ≠ T.dim a → dual a v = 0
  mk_dual : ∀ a ∈ S, ∀ b ∈ S, T.dim b = T.dim a →
    ∑ v, (T.mark b true v : ℤ) * dual a v = if b = a then 1 else 0

namespace Part

variable {D : NUCat.{0}} {T : ArrowTable D} (S : Part T)

/-! ## The shape of a part -/

/-- One step down inside the part. -/
def step (e : Bool) (a : {a // a ∈ S.S}) : {a // a ∈ S.S} :=
  if h : 0 < T.dim a.1 then ⟨T.f e a.1, S.closed e a.1 a.2 h⟩ else a

theorem step_val (e : Bool) (a : {a // a ∈ S.S}) (h : 0 < T.dim a.1) :
    (S.step e a).1 = T.f e a.1 := by
  rw [step, dite_eq_left h]

theorem step_step (a : {a // a ∈ S.S}) (h : 1 < T.dim a.1) (e : Bool) :
    S.step e (S.step true a) = S.step e (S.step false a) := by
  have h₀ : 0 < T.dim a.1 := by omega
  have h₁ := T.dim_f true a.1 h₀
  have h₂ := T.dim_f false a.1 h₀
  have h₃ := S.step_val true a h₀
  have h₄ := S.step_val false a h₀
  have h₅ := S.step_val e (S.step true a) (by rw [h₃]; omega)
  have h₆ := S.step_val e (S.step false a) (by rw [h₄]; omega)
  refine Subtype.ext ?_
  rw [h₅, h₆, h₃, h₄, T.ff e a.1 h]

/-- The part as a globular set. -/
def glob : Glob where
  B := {a // a ∈ S.S}
  dim a := T.dim a.1
  f := S.step
  dim_f e a h := by
    have h' : T.dim (S.step e a).1 + 1 = T.dim a.1 := by
      rw [S.step_val e a h]
      exact T.dim_f e a.1 h
    exact h'
  ff e a h := S.step_step a h e
  rk a := S.rk a.1
  rk_s a h := by
    have h' : S.rk (S.step false a).1 < S.rk a.1 := by
      rw [S.step_val false a h]
      exact S.rk_s a.1 a.2 h
    exact h'
  rk_t a h := by
    have h' : S.rk a.1 < S.rk (S.step true a).1 := by
      rw [S.step_val true a h]
      exact S.rk_t a.1 a.2 h
    exact h'

theorem glob_f (e : Bool) (a : S.glob.B) (h : 0 < T.dim a.1) : (S.glob.f e a).1 = T.f e a.1 :=
  S.step_val e a h

/-- The complex of the part. -/
abbrev cx : DirCx := S.glob.cx

theorem good : S.cx.Good := S.glob.good

theorem exists_map : ∃ φ : S.cx.nu S.good ⟶ D, ∀ b : S.glob.B,
    φ.toFun (DirCx.atom S.good b) = T.val b.1 :=
  Glob.exists_map (γ := fun b : S.glob.B => T.val b.1) (fun b => T.val_dim b.1)
    (fun b h => (T.val_src b.1 h).trans (congrArg T.val (S.glob_f false b h)).symm)
    fun b h => (T.val_tgt b.1 h).trans (congrArg T.val (S.glob_f true b h)).symm

/-- The functor to `D`. -/
noncomputable def map : S.cx.nu S.good ⟶ D := Classical.choose S.exists_map

theorem map_atom (b : S.glob.B) : S.map.toFun (DirCx.atom S.good b) = T.val b.1 :=
  Classical.choose_spec S.exists_map b

/-! ## Marked arrows of the shape -/

variable {S}

/-- The arrow `x` of the shape has the marks `m`. -/
def Marks (x : S.cx.Cell) (m : Bool → T.V → ℕ) : Prop :=
  ∀ e v, ∑ b : S.glob.B, (if T.dim b.1 = T.vdim v then x.x e b * T.mark b.1 true v else 0) = m e v

/-- The marks determine the arrow. -/
theorem Marks.x_eq {x : S.cx.Cell} {m : Bool → T.V → ℕ} (h : Marks x m) (e : Bool)
    (b : S.glob.B) : (x.x e b : ℤ) = ∑ v, (m e v : ℤ) * S.dual b.1 v := by
  have h₁ (v : T.V) : (m e v : ℤ) * S.dual b.1 v = ∑ c : S.glob.B,
      ((if T.dim c.1 = T.vdim v then x.x e c * T.mark c.1 true v else 0 : ℕ) : ℤ) *
        S.dual b.1 v := by
    rw [← h e v, Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun v _ => h₁ v, Finset.sum_comm, Finset.sum_eq_single b]
  · have h₂ (v : T.V) :
        ((if T.dim b.1 = T.vdim v then x.x e b * T.mark b.1 true v else 0 : ℕ) : ℤ) *
        S.dual b.1 v = (x.x e b : ℤ) * ((T.mark b.1 true v : ℤ) * S.dual b.1 v) := by
      by_cases hv : T.dim b.1 = T.vdim v
      · rw [ite_eq_left hv, Nat.cast_mul, mul_assoc]
      · rw [S.dual_dim b.1 b.2 v fun h => hv h.symm, mul_zero, mul_zero, mul_zero]
    rw [Finset.sum_congr rfl fun v _ => h₂ v, ← Finset.mul_sum, S.mk_dual b.1 b.2 b.1 b.2 rfl,
      ite_eq_left rfl, mul_one]
  · intro c _ hc
    by_cases hd : T.dim c.1 = T.dim b.1
    · have h₂ (v : T.V) :
          ((if T.dim c.1 = T.vdim v then x.x e c * T.mark c.1 true v else 0 : ℕ) : ℤ) *
            S.dual b.1 v = (x.x e c : ℤ) * ((T.mark c.1 true v : ℤ) * S.dual b.1 v) := by
        by_cases hv : T.dim c.1 = T.vdim v
        · rw [ite_eq_left hv, Nat.cast_mul, mul_assoc]
        · rw [S.dual_dim b.1 b.2 v fun h => hv (hd.trans h.symm), mul_zero, mul_zero, mul_zero]
      rw [Finset.sum_congr rfl fun v _ => h₂ v, ← Finset.mul_sum, S.mk_dual b.1 b.2 c.1 c.2 hd,
        ite_eq_right fun h => hc (Subtype.ext h), mul_zero]
    · refine Finset.sum_eq_zero fun v _ => ?_
      by_cases hv : T.dim c.1 = T.vdim v
      · rw [S.dual_dim b.1 b.2 v fun h => hd (hv.trans h), mul_zero]
      · rw [ite_eq_right hv, Nat.cast_zero, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem Marks.unique {x y : S.cx.Cell} {m : Bool → T.V → ℕ} (h : Marks x m) (h' : Marks y m) :
    x = y :=
  DirCx.cell_eq fun e b => Nat.cast_injective (R := ℤ) ((h.x_eq e b).trans (h'.x_eq e b).symm)

theorem Marks.congr {x : S.cx.Cell} {m m' : Bool → T.V → ℕ} (h : Marks x m)
    (hm : ∀ e v, m e v = m' e v) : Marks x m' := fun e v => (h e v).trans (hm e v)

theorem Marks.cut {x : S.cx.Cell} {m : Bool → T.V → ℕ} (h : Marks x m) (s : Bool) (k : ℕ) :
    Marks (x.cut s k) (cutMark T.vdim s k m) := by
  intro e v
  have h₁ (b : S.glob.B) (hb : T.dim b.1 = T.vdim v) : (x.cut s k).x e b =
      if T.vdim v < k then x.x e b else if T.vdim v = k then x.x s b else 0 := by
    rw [← hb]
    exact DirCx.cut_x s k x e b
  rcases Nat.lt_trichotomy (T.vdim v) k with hv | hv | hv
  · rw [cutMark, ite_eq_left hv, ← h e v]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : T.dim b.1 = T.vdim v
    · rw [ite_eq_left hb, ite_eq_left hb, h₁ b hb, ite_eq_left hv]
    · rw [ite_eq_right hb, ite_eq_right hb]
  · rw [cutMark, ite_eq_right (by omega), ite_eq_left hv, ← h s v]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : T.dim b.1 = T.vdim v
    · rw [ite_eq_left hb, ite_eq_left hb, h₁ b hb, ite_eq_right (by omega), ite_eq_left hv]
    · rw [ite_eq_right hb, ite_eq_right hb]
  · rw [cutMark, ite_eq_right (by omega), ite_eq_right (by omega)]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : T.dim b.1 = T.vdim v
    · rw [ite_eq_left hb, h₁ b hb, ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]
    · rw [ite_eq_right hb]

theorem Marks.comp {x y : S.cx.Cell} {m m' : Bool → T.V → ℕ} (h : Marks x m) (h' : Marks y m')
    {k : ℕ} (g : x.cut true k = y.cut false k) : Marks (x.comp k y g) (compMark T.vdim k m m') := by
  intro e v
  rcases Nat.lt_trichotomy (T.vdim v) k with hv | hv | hv
  · rw [compMark, ite_eq_left hv, ← h e v]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : T.dim b.1 = T.vdim v
    · have h₁ : (x.comp k y g).x e b = x.x e b :=
        DirCx.compX_lt x.x y.x e (show T.dim b.1 < k by omega)
      rw [ite_eq_left hb, ite_eq_left hb, h₁]
    · rw [ite_eq_right hb, ite_eq_right hb]
  · rw [compMark, ite_eq_right (by omega), ite_eq_left hv]
    cases e
    · rw [ite_eq_right Bool.false_ne_true, ← h false v]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : T.dim b.1 = T.vdim v
      · have h₁ : (x.comp k y g).x false b = x.x false b :=
          DirCx.compX_false x.x y.x (show T.dim b.1 = k by omega)
        rw [ite_eq_left hb, ite_eq_left hb, h₁]
      · rw [ite_eq_right hb, ite_eq_right hb]
    · rw [ite_eq_left rfl, ← h' true v]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : T.dim b.1 = T.vdim v
      · have h₁ : (x.comp k y g).x true b = y.x true b :=
          DirCx.compX_true x.x y.x (show T.dim b.1 = k by omega)
        rw [ite_eq_left hb, ite_eq_left hb, h₁]
      · rw [ite_eq_right hb, ite_eq_right hb]
  · rw [compMark, ite_eq_right (by omega), ite_eq_right (by omega), ← h e v, ← h' e v,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : T.dim b.1 = T.vdim v
    · have h₁ : (x.comp k y g).x e b = x.x e b + y.x e b :=
        DirCx.compX_gt x.x y.x e (show k < T.dim b.1 by omega)
      rw [ite_eq_left hb, ite_eq_left hb, ite_eq_left hb, h₁, add_mul]
    · rw [ite_eq_right hb, ite_eq_right hb, ite_eq_right hb]

/-- The marks of an atom from the dimension of the arrow upwards. -/
theorem marks_atom_ge (a : S.glob.B) (e : Bool) (v : T.V) (hv : T.dim a.1 ≤ T.vdim v) :
    ∑ b : S.glob.B, (if T.dim b.1 = T.vdim v then
      (DirCx.atom S.good a).x e b * T.mark b.1 true v else 0) = T.mark a.1 e v := by
  rcases Nat.lt_or_ge (T.dim a.1) (T.vdim v) with hv' | hv'
  · rw [T.mk_gt a.1 e v hv']
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : T.dim b.1 = T.vdim v
    · have h₁ : (DirCx.atom S.good a).x e b = 0 :=
        DirCx.atomX_gt e (show T.dim a.1 < T.dim b.1 by omega)
      rw [ite_eq_left hb, h₁, zero_mul]
    · rw [ite_eq_right hb]
  · have hv₀ : T.vdim v = T.dim a.1 := by omega
    have h₁ : T.mark a.1 e v = T.mark a.1 true v := by
      cases e
      · exact T.mk_top a.1 v hv₀
      · rfl
    rw [h₁, Finset.sum_eq_single a]
    · have h₂ : (DirCx.atom S.good a).x e a = 1 :=
        DirCx.atomX_self (K := S.glob.cx) a e
      rw [ite_eq_left hv₀.symm, h₂, one_mul]
    · intro b _ hb
      by_cases hd : T.dim b.1 = T.vdim v
      · have h₂ : (DirCx.atom S.good a).x e b = if b = a then 1 else 0 :=
          DirCx.atomX_top e (show T.dim b.1 = T.dim a.1 by omega)
        rw [ite_eq_left hd, h₂, ite_eq_right hb, zero_mul]
      · rw [ite_eq_right hd]
    · exact fun h => absurd (Finset.mem_univ _) h

/-- The atom of an arrow of the part has the marks of that arrow. -/
theorem marks_atom (n : ℕ) : ∀ a : S.glob.B, T.dim a.1 = n →
    Marks (DirCx.atom S.good a) (T.mark a.1) := by
  induction n with
  | zero =>
    intro a ha e v
    exact marks_atom_ge a e v (by omega)
  | succ n ih =>
    intro a ha e v
    rcases Nat.lt_or_ge (T.vdim v) (T.dim a.1) with hv | hv
    · have h₀ : 0 < T.dim a.1 := by omega
      have h₁ := T.dim_f e a.1 h₀
      have h₂ := S.glob_f e a h₀
      have h₃ := ih (S.glob.f e a) (by rw [h₂]; omega) e v
      rw [T.mk_lt a.1 e v hv, ← h₂, ← h₃]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : T.dim b.1 = T.vdim v
      · have h₄ : (DirCx.atom S.good a).cut e (T.dim a.1 - 1) =
            DirCx.atom S.good (S.glob.f e a) := S.glob.atom_cut e h₀
        have h₅ : ((DirCx.atom S.good a).cut e (T.dim a.1 - 1)).x e b =
            (DirCx.atom S.good a).x e b := by
          have h₆ := DirCx.cut_x e (T.dim a.1 - 1) (DirCx.atom S.good a) e b
          have h₇ : S.cx.dim b = T.dim b.1 := rfl
          rw [h₇] at h₆
          rcases Nat.lt_or_ge (T.dim b.1) (T.dim a.1 - 1) with h₈ | h₈
          · rwa [ite_eq_left h₈] at h₆
          · rwa [ite_eq_right (by omega), ite_eq_left (by omega)] at h₆
        rw [ite_eq_left hb, ite_eq_left hb, ← h₅, h₄]
      · rw [ite_eq_right hb, ite_eq_right hb]
    · exact marks_atom_ge a e v hv

/-! ## Arrows that are reached -/

variable (S)

/-- Composed of arrows of the part by composites of the list. -/
inductive Reach : T.A → Prop
  | mem {a : T.A} (h : a ∈ S.S) : Reach a
  | comp {k : ℕ} {a b c : T.A} (h : T.Comp k a b c) (ha : Reach a) (hb : Reach b) : Reach c

variable {S}

/-- A reached arrow is an arrow of the shape: with the same marks and with the right value. -/
theorem Reach.exists_cell {a : T.A} (h : S.Reach a) :
    ∃ x : S.cx.Cell, Marks x (T.mark a) ∧ S.map.toFun x = T.val a := by
  induction h with
  | @mem a h =>
    let b : S.glob.B := (⟨a, h⟩ : {a // a ∈ S.S})
    exact ⟨DirCx.atom S.good b, marks_atom _ b rfl, S.map_atom b⟩
  | @comp k a b c h _ _ iha ihb =>
    obtain ⟨x, hx, hx'⟩ := iha
    obtain ⟨y, hy, hy'⟩ := ihb
    have g : x.cut true k = y.cut false k :=
      ((hx.cut true k).congr (T.comp_fit k a b c h)).unique (hy.cut false k)
    refine ⟨x.comp k y g, (hx.comp hy g).congr fun e v => (T.comp_mk k a b c h e v).symm, ?_⟩
    obtain ⟨g', e⟩ := S.map.map_comp k x y g
    have h₁ : D.str.Is k (T.val a) (T.val b) (S.map.toFun (x.comp k y g)) := by
      rw [← hx', ← hy']
      exact ⟨g', e.symm⟩
    exact h₁.unique (T.comp_val k a b c h)

/-- The arrow of the shape that belongs to a reached arrow. -/
noncomputable def Reach.cell {a : T.A} (h : S.Reach a) : S.cx.Cell := Classical.choose h.exists_cell

theorem Reach.marks {a : T.A} (h : S.Reach a) : Marks h.cell (T.mark a) :=
  (Classical.choose_spec h.exists_cell).1

theorem Reach.map_cell {a : T.A} (h : S.Reach a) : S.map.toFun h.cell = T.val a :=
  (Classical.choose_spec h.exists_cell).2

theorem Reach.hasDim {a : T.A} (h : S.Reach a) : S.cx.cat.HasDim (T.dim a) h.cell :=
  (NUCat.Hom.hasDim_iff (C := S.cx.nu S.good) S.map).1 (by
    have h₁ := T.val_dim a
    rw [← h.map_cell] at h₁
    exact h₁)

/-- Going one step down. -/
theorem Reach.cell_f {a : T.A} (h : S.Reach a) (e : Bool) (ha : 0 < T.dim a)
    (h' : S.Reach (T.f e a)) : h.cell.cut e (T.dim a - 1) = h'.cell := by
  have h₀ := T.dim_f e a ha
  refine ((h.marks.cut e (T.dim a - 1)).congr fun e' v => ?_).unique h'.marks
  rcases Nat.lt_trichotomy (T.vdim v) (T.dim a - 1) with hv | hv | hv
  · have h₁ : 1 < T.dim a := by omega
    have h₂ := T.dim_f e' a ha
    rw [cutMark, ite_eq_left hv, T.mk_lt a e' v (by omega), T.mk_lt (T.f e' a) e' v (by omega),
      T.mk_lt (T.f e a) e' v (by omega)]
    cases e <;> cases e'
    · rfl
    · rw [T.ff true a h₁]
    · rw [T.ff false a h₁]
    · rfl
  · rw [cutMark, ite_eq_right (by omega), ite_eq_left hv, T.mk_lt a e v (by omega)]
    have h₁ := T.mk_top (T.f e a) v (by omega)
    cases e <;> cases e'
    · rfl
    · exact h₁
    · exact h₁.symm
    · rfl
  · rw [cutMark, ite_eq_right (by omega), ite_eq_right (by omega),
      T.mk_gt (T.f e a) e' v (by omega)]

/-! ## The chain map -/

variable {S' : Part T}

/-- The coefficients of the chain map. -/
noncomputable def coef (h : ∀ a ∈ S'.S, S.Reach a) (a : S'.glob.B) (b : S.glob.B) : ℕ :=
  if T.dim b.1 = T.dim a.1 then (h a.1 a.2).cell.x false b else 0

/-- Modulo 2 the coefficients can be computed from the table. -/
theorem coef_eq (h : ∀ a ∈ S'.S, S.Reach a) (a : S'.glob.B) (b : S.glob.B) :
    (coef h a b : ℤ) =
      if T.dim b.1 = T.dim a.1 then ∑ v, (T.mark a.1 false v : ℤ) * S.dual b.1 v else 0 := by
  by_cases hd : T.dim b.1 = T.dim a.1
  · rw [coef, ite_eq_left hd, ite_eq_left hd]
    exact (h a.1 a.2).marks.x_eq false b
  · rw [coef, ite_eq_right hd, ite_eq_right hd, Nat.cast_zero]

theorem coef_comm (h : ∀ a ∈ S'.S, S.Reach a) (a : S'.glob.B) (b : S.glob.B) :
    ∑ e, (coef h a e : ℤ) * S.cx.d e b = ∑ e, S'.cx.d a e * (coef h e b : ℤ) := by
  by_cases ha : T.dim b.1 + 1 = T.dim a.1
  · have h₀ : 0 < T.dim a.1 := by omega
    have h₁ : ∑ e, (coef h a e : ℤ) * S.cx.d e b =
        ((h a.1 a.2).cell.x true b : ℤ) - (h a.1 a.2).cell.x false b := by
      rw [← (h a.1 a.2).cell.bdry false b]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : T.dim e.1 = T.dim a.1
      · rw [coef, ite_eq_left he]
      · have h₂ : S.cx.d e b = 0 :=
          DirCx.d_eq_zero (show T.dim b.1 + 1 ≠ T.dim e.1 from fun h => he (h.symm.trans ha))
        rw [h₂, mul_zero, mul_zero]
    have h₂ : ∑ e, S'.cx.d a e * (coef h e b : ℤ) =
        (coef h (S'.glob.f true a) b : ℤ) - coef h (S'.glob.f false a) b :=
      S'.glob.sum_bd1_sub (fun e => (coef h e b : ℤ)) h₀
    have h₃ (s : Bool) : coef h (S'.glob.f s a) b = (h a.1 a.2).cell.x s b := by
      have h₄ := S'.glob_f s a h₀
      have h₅ := T.dim_f s a.1 h₀
      have h₆ : S.Reach (T.f s a.1) := h _ (S'.closed s a.1 a.2 h₀)
      have h₇ : (h (S'.glob.f s a).1 (S'.glob.f s a).2).cell = h₆.cell :=
        (h (S'.glob.f s a).1 (S'.glob.f s a).2).marks.unique (by rw [h₄]; exact h₆.marks)
      rw [coef, ite_eq_left (by rw [h₄]; omega), h₇, ← (h a.1 a.2).cell_f s h₀ h₆]
      have h₈ := DirCx.cut_x s (T.dim a.1 - 1) (h a.1 a.2).cell false b
      have h₉ : S.cx.dim b = T.dim b.1 := rfl
      rwa [h₉, ite_eq_right (by omega), ite_eq_left (by omega)] at h₈
    rw [h₁, h₂, h₃ true, h₃ false]
  · have h₁ : ∑ e, (coef h a e : ℤ) * S.cx.d e b = 0 := by
      refine Finset.sum_eq_zero fun e _ => ?_
      by_cases he : T.dim e.1 = T.dim a.1
      · have h₂ : S.cx.d e b = 0 :=
          DirCx.d_eq_zero (show T.dim b.1 + 1 ≠ T.dim e.1 from fun h => ha (h.trans he))
        rw [h₂, mul_zero]
      · rw [coef, ite_eq_right he, Nat.cast_zero, zero_mul]
    have h₂ : ∑ e, S'.cx.d a e * (coef h e b : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun e _ => ?_
      by_cases he : T.dim b.1 = T.dim e.1
      · have h₃ : S'.cx.d a e = 0 :=
          DirCx.d_eq_zero (show T.dim e.1 + 1 ≠ T.dim a.1 from fun h => ha (by omega))
        rw [h₃, zero_mul]
      · have h₃ : coef h e b = 0 := ite_eq_right he
        rw [h₃, Nat.cast_zero, mul_zero]
    rw [h₁, h₂]

/-- The chain map from `S'` to `S`. -/
noncomputable def chMap (h : ∀ a ∈ S'.S, S.Reach a) : DirCx.ChMap S'.cx S.cx where
  c := coef h
  dim_eq a b hc := Classical.byContradiction fun h' => hc (ite_eq_right h')
  comm := coef_comm h
  aug a ha := by
    have ha' : T.dim a.1 = 0 := ha
    rw [← (h a.1 a.2).cell.aug false, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact congrArg (fun k : ℕ => if T.dim b.1 = k then (h a.1 a.2).cell.x false b else 0) ha'
  pos a := by
    obtain ⟨b, hb, hx⟩ := (DirCx.hasDim_iff.1 (h a.1 a.2).hasDim).2
    refine ⟨b, ?_⟩
    have hb' : T.dim b.1 = T.dim a.1 := hb
    have h₁ : coef h a b = (h a.1 a.2).cell.x false b := ite_eq_left hb'
    exact fun h₂ => hx (h₁.symm.trans h₂)

/-- The marks of an element, in its own dimension only. -/
def mark (S : Part T) (b : S.glob.B) (v : T.V) : ℕ :=
  if T.vdim v = T.dim b.1 then T.mark b.1 true v else 0

theorem mark_dual (b b' : S.glob.B) (h : T.dim b'.1 = T.dim b.1) :
    ∑ v, (S.mark b' v : ℤ) * S.dual b.1 v = if b' = b then 1 else 0 := by
  have h₁ : (if b' = b then (1 : ℤ) else 0) = if b'.1 = b.1 then 1 else 0 := by
    by_cases hb : b' = b
    · rw [ite_eq_left hb, ite_eq_left (congrArg Subtype.val hb)]
    · rw [ite_eq_right hb, ite_eq_right fun h => hb (Subtype.ext h)]
  rw [h₁, ← S.mk_dual b.1 b.2 b'.1 b'.2 h]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : T.vdim v = T.dim b'.1
  · rw [mark, ite_eq_left hv]
  · rw [S.dual_dim b.1 b.2 v fun h' => hv (h'.trans h.symm), mul_zero, mul_zero]

theorem mark_chMap (h : ∀ a ∈ S'.S, S.Reach a) (a : S'.glob.B) (v : T.V) :
    S'.mark a v = ∑ b, (chMap h).c a b * S.mark b v := by
  change S'.mark a v = ∑ b, coef h a b * S.mark b v
  by_cases hv : T.vdim v = T.dim a.1
  · rw [mark, ite_eq_left hv, ← T.mk_top a.1 v hv, ← (h a.1 a.2).marks false v]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : T.dim b.1 = T.vdim v
    · rw [ite_eq_left hb, coef, ite_eq_left (hb.trans hv), mark, ite_eq_left hb.symm]
    · rw [ite_eq_right hb, mark, ite_eq_right fun h => hb h.symm, mul_zero]
  · rw [mark, ite_eq_right hv]
    refine (Finset.sum_eq_zero fun b _ => ?_).symm
    by_cases hb : T.dim b.1 = T.dim a.1
    · rw [mark, ite_eq_right fun h => hv (h.trans hb), mul_zero]
    · rw [coef, ite_eq_right hb, zero_mul]

/-- The chain map takes the atom of an arrow to this arrow. -/
theorem push_atom (h : ∀ a ∈ S'.S, S.Reach a) (a : S'.glob.B) :
    (chMap h).push (DirCx.atom S'.good a) = (h a.1 a.2).cell := by
  refine Marks.unique (m := T.mark a.1) (fun e v => ?_) (h a.1 a.2).marks
  rw [← marks_atom _ a rfl e v]
  have h₁ (b : S.glob.B) : ((chMap h).push (DirCx.atom S'.good a)).x e b =
      ∑ c : S'.glob.B, (DirCx.atom S'.good a).x e c * coef h c b := rfl
  have h₂ (b : S.glob.B) : (if T.dim b.1 = T.vdim v then
      ((chMap h).push (DirCx.atom S'.good a)).x e b * T.mark b.1 true v else 0) =
        ∑ c : S'.glob.B, (DirCx.atom S'.good a).x e c * (coef h c b * S.mark b v) := by
    by_cases hb : T.dim b.1 = T.vdim v
    · rw [ite_eq_left hb, h₁, Finset.sum_mul, mark, ite_eq_left hb.symm]
      exact Finset.sum_congr rfl fun c _ => mul_assoc _ _ _
    · rw [ite_eq_right hb, mark, ite_eq_right fun h => hb h.symm]
      exact (Finset.sum_eq_zero fun c _ => by rw [mul_zero, mul_zero]).symm
  rw [Finset.sum_congr rfl fun b _ => h₂ b, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h₃ : S'.mark c v = ∑ b, coef h c b * S.mark b v := mark_chMap h c v
  rw [← Finset.mul_sum, ← h₃, mark]
  by_cases hc : T.dim c.1 = T.vdim v
  · rw [ite_eq_left hc, ite_eq_left hc.symm]
  · rw [ite_eq_right hc, ite_eq_right fun h => hc h.symm, mul_zero]

/-- The chain map respects the functors to `D`. -/
theorem chMap_map (h : ∀ a ∈ S'.S, S.Reach a) :
    (chMap h).functor S'.good S.good ≫ S.map = S'.map := by
  refine DirCx.nu_hom_ext fun a => ?_
  change S.map.toFun ((chMap h).push (DirCx.atom S'.good a)) = _
  exact (congrArg S.map.toFun (push_atom h a)).trans
    ((h a.1 a.2).map_cell.trans (S'.map_atom a).symm)

/-- **Main result.** -/
theorem exists_chMap (h : ∀ a ∈ S'.S, S.Reach a) : ∃ c : DirCx.ChMap S'.cx S.cx,
    (∀ a b, (c.c a b : ℤ) =
      if T.dim b.1 = T.dim a.1 then ∑ v, (T.mark a.1 false v : ℤ) * S.dual b.1 v else 0) ∧
    (∀ a v, S'.mark a v = ∑ b, c.c a b * S.mark b v) ∧
      c.functor S'.good S.good ≫ S.map = S'.map :=
  ⟨chMap h, coef_eq h, mark_chMap h, chMap_map h⟩

end Part

end HenryConjecture641.Lib
