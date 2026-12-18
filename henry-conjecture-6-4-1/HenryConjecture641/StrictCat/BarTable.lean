/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.BarArrows

/-!
# The two crossing bars as tables of numbers

A table gives two numbers to every element of a set `V` with a dimension: how often the element
occurs in the source half and in the target half. By the formulas of R. Steiner, *Omega-categories
and chain complexes*, arXiv:math/0403237, Definition 2.8, all tables form a strict
infinity-category (`tables`). Steiner asks in addition that the tables fit to a chain complex; for
the laws of a category this is not needed.

Here `V` is the set of the 27 cells of the two bars. The diagram is drawn in the tables
(`BarCell.drawn`), so by `Cells.Drawn.val_comp` the table of a composite is the composite of the
tables (`Arr.tab_comp`), for all arrows of the diagram at once.

The diagram of the two bars is in print: Zhenyu Sun, *Counterexamples to homotopical pasting for
positive polygraphs*, Zenodo 25218849, 15 December 2026; see also Zenodo 25337574, 17 December 2026.
-/

set_option autoImplicit false

@[expose] public section

namespace HenryConjecture641.Lib

universe u

/-! ## Tables -/

/-- Two numbers for each element of `V`: in the source half and in the target half. -/
abbrev Tab (V : Type u) : Type u := Bool → V → Nat

namespace Tab

variable {V : Type u} (dim : V → Nat)

/-- The source (`e = false`) or the target (`e = true`) in direction `k`. -/
def cut (e : Bool) (k : Nat) (x : Tab V) : Tab V := fun e' v =>
  if dim v < k then x e' v else if dim v = k then x e v else 0

/-- The composite in direction `k`. -/
def comp (k : Nat) (x y : Tab V) : Tab V := fun e v =>
  if dim v < k then x e v else if dim v = k then cond e (y true v) (x false v) else x e v + y e v

variable {dim}

section Values

variable {k : Nat} {e : Bool} {x y : Tab V} {v : V}

theorem cut_lt (h : dim v < k) (e' : Bool) : cut dim e k x e' v = x e' v := by simp [cut, h]
theorem cut_eq (h : dim v = k) (e' : Bool) : cut dim e k x e' v = x e v := by simp [cut, h]
theorem cut_gt (h : k < dim v) (e' : Bool) : cut dim e k x e' v = 0 := by
  simp [cut, Nat.lt_asymm h, Nat.ne_of_gt h]

theorem comp_lt (h : dim v < k) (e : Bool) : comp dim k x y e v = x e v := by simp [comp, h]
theorem comp_false (h : dim v = k) : comp dim k x y false v = x false v := by simp [comp, h]
theorem comp_true (h : dim v = k) : comp dim k x y true v = y true v := by simp [comp, h]
theorem comp_gt (h : k < dim v) (e : Bool) : comp dim k x y e v = x e v + y e v := by
  simp [comp, Nat.lt_asymm h, Nat.ne_of_gt h]

/-- When two tables can be composed. -/
theorem glue : cut dim true k x = cut dim false k y ↔
    ∀ v, (dim v < k → ∀ e, x e v = y e v) ∧ (dim v = k → x true v = y false v) := by
  constructor
  · intro h v
    have h (e : Bool) : cut dim true k x e v = cut dim false k y e v := by rw [h]
    refine ⟨fun hv e => ?_, fun hv => ?_⟩
    · have := h e
      rwa [cut_lt hv, cut_lt hv] at this
    · have := h true
      rwa [cut_eq hv, cut_eq hv] at this
  · intro h
    funext e v
    rcases Nat.lt_trichotomy (dim v) k with hv | hv | hv
    · rw [cut_lt hv, cut_lt hv, (h v).1 hv]
    · rw [cut_eq hv, cut_eq hv, (h v).2 hv]
    · rw [cut_gt hv, cut_gt hv]

end Values

theorem cut_cut_lt {n m : Nat} (e e' : Bool) (x : Tab V) (h : n < m) :
    cut dim e n (cut dim e' m x) = cut dim e n x := by
  funext i v
  rcases Nat.lt_trichotomy (dim v) n with hv | hv | hv
  · rw [cut_lt hv, cut_lt hv, cut_lt (Nat.lt_trans hv h)]
  · rw [cut_eq hv, cut_eq hv, cut_lt (hv ▸ h)]
  · rw [cut_gt hv, cut_gt hv]

theorem cut_cut_ge {n m : Nat} (e e' : Bool) (x : Tab V) (h : m ≤ n) :
    cut dim e n (cut dim e' m x) = cut dim e' m x := by
  funext i v
  rcases Nat.lt_trichotomy (dim v) n with hv | hv | hv
  · rw [cut_lt hv]
  · rw [cut_eq hv]
    rcases Nat.lt_or_eq_of_le h with h | h
    · rw [cut_gt (hv ▸ h), cut_gt (hv ▸ h)]
    · rw [cut_eq (hv.trans h.symm), cut_eq (hv.trans h.symm)]
  · rw [cut_gt hv, cut_gt (Nat.lt_of_le_of_lt h hv)]

theorem cut_comp_gt {n k : Nat} (e : Bool) (x y : Tab V) (h : cut dim true n x = cut dim false n y)
    (hk : n < k) : cut dim true n (cut dim e k x) = cut dim false n (cut dim e k y) ∧
      cut dim e k (comp dim n x y) = comp dim n (cut dim e k x) (cut dim e k y) := by
  refine ⟨by rw [cut_cut_lt _ _ _ hk, cut_cut_lt _ _ _ hk, h], ?_⟩
  funext i v
  rcases Nat.lt_trichotomy (dim v) n with hv | hv | hv
  · have hv' := Nat.lt_trans hv hk
    rw [comp_lt hv, cut_lt hv', cut_lt hv', comp_lt hv]
  · have hv' : dim v < k := hv ▸ hk
    cases i
    · rw [comp_false hv, cut_lt hv', cut_lt hv', comp_false hv]
    · rw [comp_true hv, cut_lt hv', cut_lt hv', comp_true hv]
  · rw [comp_gt hv]
    rcases Nat.lt_trichotomy (dim v) k with hv' | hv' | hv'
    · rw [cut_lt hv', cut_lt hv', cut_lt hv', comp_gt hv]
    · rw [cut_eq hv', cut_eq hv', cut_eq hv', comp_gt hv]
    · rw [cut_gt hv', cut_gt hv', cut_gt hv']

theorem comp_assoc (n : Nat) (x y z : Tab V) :
    comp dim n x (comp dim n y z) = comp dim n (comp dim n x y) z := by
  funext i v
  rcases Nat.lt_trichotomy (dim v) n with hv | hv | hv
  · rw [comp_lt hv, comp_lt hv, comp_lt hv]
  · cases i
    · rw [comp_false hv, comp_false hv, comp_false hv]
    · rw [comp_true hv, comp_true hv, comp_true hv]
  · rw [comp_gt hv, comp_gt hv, comp_gt hv, comp_gt hv, Nat.add_assoc]

variable (dim) in
/-- **The strict infinity-category of all tables.** -/
def cat (d : Nat) (hd : ∀ v, dim v ≤ d) : InfCat (Tab V) where
  src := cut dim false
  tgt := cut dim true
  comp k x y _ := comp dim k x y
  exists_dim x := by
    refine ⟨d + 1, ?_, ?_⟩ <;>
    · funext e v
      exact cut_lt (Nat.lt_succ_of_le (hd v)) e
  src_src_lt x h := cut_cut_lt _ _ x h
  src_tgt_lt x h := cut_cut_lt _ _ x h
  tgt_src_lt x h := cut_cut_lt _ _ x h
  tgt_tgt_lt x h := cut_cut_lt _ _ x h
  src_src_ge x h := cut_cut_ge _ _ x h
  src_tgt_ge x h := cut_cut_ge _ _ x h
  tgt_src_ge x h := cut_cut_ge _ _ x h
  tgt_tgt_ge x h := cut_cut_ge _ _ x h
  src_comp_self k x h := by
    funext e v
    rcases Nat.lt_trichotomy (dim v) k with hv | hv | hv
    · rw [comp_lt hv, cut_lt hv]
    · cases e
      · rw [comp_false hv, cut_eq hv]
      · rw [comp_true hv]
    · rw [comp_gt hv, cut_gt hv, Nat.zero_add]
  comp_tgt_self k x h := by
    funext e v
    rcases Nat.lt_trichotomy (dim v) k with hv | hv | hv
    · rw [comp_lt hv]
    · cases e
      · rw [comp_false hv]
      · rw [comp_true hv, cut_eq hv]
    · rw [comp_gt hv, cut_gt hv, Nat.add_zero]
  src_comp k x y h := by
    funext e v
    rcases Nat.lt_trichotomy (dim v) k with hv | hv | hv
    · rw [cut_lt hv, cut_lt hv, comp_lt hv]
    · rw [cut_eq hv, cut_eq hv, comp_false hv]
    · rw [cut_gt hv, cut_gt hv]
  tgt_comp k x y h := by
    funext e v
    rcases Nat.lt_trichotomy (dim v) k with hv | hv | hv
    · rw [cut_lt hv, cut_lt hv, comp_lt hv, (glue.1 h v).1 hv]
    · rw [cut_eq hv, cut_eq hv, comp_true hv]
    · rw [cut_gt hv, cut_gt hv]
  src_comp_gt x y h hk := by
    obtain ⟨h₁, h₂⟩ := cut_comp_gt false x y h hk
    exact ⟨h₁, h₂⟩
  tgt_comp_gt x y h hk := by
    obtain ⟨h₁, h₂⟩ := cut_comp_gt true x y h hk
    exact ⟨h₁, h₂⟩
  assoc k x y z h₁ h₂ := by
    have h₃ : cut dim true k x = cut dim false k y := glue.2 fun v => by
      refine ⟨fun hv e => ?_, fun hv => ?_⟩
      · rw [(glue.1 h₂ v).1 hv, comp_lt hv]
      · rw [(glue.1 h₂ v).2 hv, comp_false hv]
    refine ⟨h₃, glue.2 fun v => ⟨fun hv e => ?_, fun hv => ?_⟩, comp_assoc k x y z⟩
    · rw [comp_lt hv, (glue.1 h₃ v).1 hv, (glue.1 h₁ v).1 hv]
    · rw [comp_true hv, (glue.1 h₁ v).2 hv]
  assoc' k x y z h₃ h₄ := by
    have h₁ : cut dim true k y = cut dim false k z := glue.2 fun v => by
      refine ⟨fun hv e => ?_, fun hv => ?_⟩
      · rw [← (glue.1 h₄ v).1 hv, comp_lt hv, (glue.1 h₃ v).1 hv]
      · rw [← (glue.1 h₄ v).2 hv, comp_true hv]
    refine ⟨h₁, glue.2 fun v => ⟨fun hv e => ?_, fun hv => ?_⟩, (comp_assoc k x y z).symm⟩
    · rw [comp_lt hv, (glue.1 h₃ v).1 hv]
    · rw [comp_false hv, (glue.1 h₃ v).2 hv]
  interchange {k n} x y z w h₁ h₂ h₃ hk := by
    have g₁ := glue.1 h₁
    have g₂ := glue.1 h₂
    have g₃ := glue.1 h₃
    have low {v : V} (hv : dim v ≤ k) : dim v < n := Nat.lt_of_le_of_lt hv hk
    refine ⟨glue.2 fun v => ⟨fun hv e => ?_, fun hv => ?_⟩,
      glue.2 fun v => ⟨fun hv e => ?_, fun hv => ?_⟩,
      glue.2 fun v => ⟨fun hv e => ?_, fun hv => ?_⟩, ?_⟩
    · have := (g₃ v).1 hv e
      rwa [comp_lt (Nat.lt_trans hv hk), comp_lt (Nat.lt_trans hv hk)] at this
    · have := (g₃ v).2 hv
      rwa [comp_lt (hv ▸ hk), comp_lt (hv ▸ hk)] at this
    · have := (g₃ v).1 hv e
      rwa [comp_lt (Nat.lt_trans hv hk), comp_lt (Nat.lt_trans hv hk),
        (g₁ v).1 (Nat.lt_trans hv hk), (g₂ v).1 (Nat.lt_trans hv hk)] at this
    · have := (g₃ v).2 hv
      rwa [comp_lt (hv ▸ hk), comp_lt (hv ▸ hk), (g₁ v).1 (hv ▸ hk), (g₂ v).1 (hv ▸ hk)] at this
    · rcases Nat.lt_trichotomy (dim v) k with hv' | hv' | hv'
      · rw [comp_lt hv', comp_lt hv', (g₁ v).1 hv]
      · cases e
        · rw [comp_false hv', comp_false hv', (g₁ v).1 hv]
        · rw [comp_true hv', comp_true hv', (g₂ v).1 hv]
      · rw [comp_gt hv', comp_gt hv', (g₁ v).1 hv, (g₂ v).1 hv]
    · have hv' : k < dim v := hv ▸ hk
      rw [comp_gt hv', comp_gt hv', (g₁ v).2 hv, (g₂ v).2 hv]
    · funext e v
      rcases Nat.lt_trichotomy (dim v) n with hv | hv | hv
      · rcases Nat.lt_trichotomy (dim v) k with hv' | hv' | hv'
        · rw [comp_lt hv', comp_lt hv, comp_lt hv, comp_lt hv']
        · rw [comp_lt hv]
          cases e
          · rw [comp_false hv', comp_false hv', comp_lt hv]
          · rw [comp_true hv', comp_true hv', comp_lt hv]
        · rw [comp_gt hv', comp_lt hv, comp_lt hv, comp_lt hv, comp_gt hv']
      · have hv' : k < dim v := hv ▸ hk
        rw [comp_gt hv']
        cases e
        · rw [comp_false hv, comp_false hv, comp_false hv, comp_gt hv']
        · rw [comp_true hv, comp_true hv, comp_true hv, comp_gt hv']
      · have hv' : k < dim v := Nat.lt_trans hk hv
        rw [comp_gt hv', comp_gt hv, comp_gt hv, comp_gt hv, comp_gt hv', comp_gt hv']
        omega

end Tab

/-! ## The 27 cells -/

/-- The cells of the two bars. At the four places stand `P`, `P'` and the 3-cells between them. -/
inductive BarCell
  | x (i : Fin 3) | f (i : Fin 3) | g (i : Fin 3)
  | l1 (y : St) | l2 (y : St) | r4 (y : St) | r3 (y : St)
  | A | B
  deriving DecidableEq, Repr

/-- A statement about all four states can be decided. -/
instance St.decAll (p : St → Prop) [DecidablePred p] : Decidable (∀ y, p y) :=
  decidable_of_iff (p .p ∧ p .p' ∧ p .a ∧ p .s)
    ⟨fun h y => match y with
      | .p => h.1
      | .p' => h.2.1
      | .a => h.2.2.1
      | .s => h.2.2.2, fun h => ⟨h _, h _, h _, h _⟩⟩

instance St.decAllOption (p : Option St → Prop) [DecidablePred p] : Decidable (∀ y, p y) :=
  decidable_of_iff (p none ∧ ∀ y, p (some y))
    ⟨fun h y => match y with
      | none => h.1
      | some y => h.2 y, fun h => ⟨h _, fun _ => h _⟩⟩

instance Col.decAll (p : Col → Prop) [DecidablePred p] : Decidable (∀ c, p c) :=
  decidable_of_iff ((∀ i, p (.e i)) ∧ (∀ y, p (.lo y)) ∧ (∀ y, p (.hi y)) ∧ ∀ y z, p (.both y z))
    ⟨fun h c => match c with
      | .e i => h.1 i
      | .lo y => h.2.1 y
      | .hi y => h.2.2.1 y
      | .both y z => h.2.2.2 y z,
     fun h => ⟨fun _ => h _, fun _ => h _, fun _ => h _, fun _ _ => h _⟩⟩

instance BarCell.decAll (p : BarCell → Prop) [DecidablePred p] : Decidable (∀ c, p c) :=
  decidable_of_iff ((∀ i, p (.x i)) ∧ (∀ i, p (.f i)) ∧ (∀ i, p (.g i)) ∧ (∀ y, p (.l1 y)) ∧
      (∀ y, p (.l2 y)) ∧ (∀ y, p (.r4 y)) ∧ (∀ y, p (.r3 y)) ∧ p .A ∧ p .B)
    ⟨fun h c => match c with
      | .x i => h.1 i
      | .f i => h.2.1 i
      | .g i => h.2.2.1 i
      | .l1 y => h.2.2.2.1 y
      | .l2 y => h.2.2.2.2.1 y
      | .r4 y => h.2.2.2.2.2.1 y
      | .r3 y => h.2.2.2.2.2.2.1 y
      | .A => h.2.2.2.2.2.2.2.1
      | .B => h.2.2.2.2.2.2.2.2,
     fun h => ⟨fun _ => h _, fun _ => h _, fun _ => h _, fun _ => h _, fun _ => h _, fun _ => h _,
      fun _ => h _, h _, h _⟩⟩

instance Arr.decAll (p : Arr → Prop) [DecidablePred p] : Decidable (∀ t, p t) :=
  decidable_of_iff ((∀ i, p (.pt i)) ∧ (∀ c, p (.L c)) ∧ (∀ c, p (.R c)) ∧ (∀ c d, p (.LR c d)) ∧
      (∀ u v, p (.A u v)) ∧ (∀ u v, p (.B u v)) ∧ p .AB)
    ⟨fun h t => match t with
      | .pt i => h.1 i
      | .L c => h.2.1 c
      | .R c => h.2.2.1 c
      | .LR c d => h.2.2.2.1 c d
      | .A u v => h.2.2.2.2.1 u v
      | .B u v => h.2.2.2.2.2.1 u v
      | .AB => h.2.2.2.2.2.2,
     fun h => ⟨fun _ => h _, fun _ => h _, fun _ => h _, fun _ _ => h _, fun _ _ => h _,
      fun _ _ => h _, h _⟩⟩

instance (x y : Tab BarCell) : Decidable (x = y) :=
  decidable_of_iff (∀ e v, x e v = y e v)
    ⟨fun h => funext fun e => funext fun v => h e v, fun h _ _ => h ▸ rfl⟩

namespace BarCell

/-- The dimension of a cell. -/
def dim : BarCell → Nat
  | x _ => 0
  | f _ | g _ => 1
  | l1 y | l2 y | r4 y | r3 y => y.dim
  | A | B => 4

theorem dim_le (v : BarCell) : v.dim ≤ 4 := by revert v; decide

/-- The category of tables over the 27 cells. -/
def tables : InfCat (Tab BarCell) := Tab.cat dim 4 dim_le

/-- The table with a one at the listed cells: `m` in both halves, `s` in the source half, `t` in the
target half. -/
def tabOf (m s t : List BarCell) : Tab BarCell := fun e v =>
  if v ∈ m ∨ v ∈ cond e t s then 1 else 0

/-- What a state adds to the source and to the target half: the 2-cells at its ends. -/
def ends (g : St → BarCell) : St → List BarCell × List BarCell
  | .p | .p' => ([], [])
  | .a | .s => ([g .p], [g .p'])

/-- The tables of the 27 cells. -/
def cells : Cells (Tab BarCell) where
  x i := tabOf [x i] [] []
  f i := tabOf [f i] [x 0] [x 1]
  g i := tabOf [g i] [x 1] [x 2]
  l1 y := tabOf [l1 y] (x 0 :: f 0 :: (ends l1 y).1) (x 1 :: f 1 :: (ends l1 y).2)
  l2 y := tabOf [l2 y] (x 0 :: f 1 :: (ends l2 y).1) (x 1 :: f 2 :: (ends l2 y).2)
  r4 y := tabOf [r4 y] (x 1 :: g 0 :: (ends r4 y).1) (x 2 :: g 1 :: (ends r4 y).2)
  r3 y := tabOf [r3 y] (x 1 :: g 1 :: (ends r3 y).1) (x 2 :: g 2 :: (ends r3 y).2)
  A := tabOf [A] [x 0, f 0, g 1, l1 .p, r3 .p, l1 .a, r3 .a]
    [x 2, f 1, g 2, l1 .p', r3 .p', l1 .s, r3 .s]
  B := tabOf [B] [x 0, f 1, g 0, l2 .p, r4 .p, l2 .a, r4 .a]
    [x 2, f 2, g 1, l2 .p', r4 .p', l2 .s, r4 .s]

open InfCat

theorem hom_iff {k : Nat} {x s t : Tab BarCell} :
    tables.Hom k x s t ↔ Tab.cut dim false k x = s ∧ Tab.cut dim true k x = t :=
  ⟨fun h => ⟨h.src, h.tgt⟩, fun h => ⟨h.1, h.2⟩⟩

instance (k : Nat) (x s t : Tab BarCell) : Decidable (tables.Hom k x s t) :=
  decidable_of_iff _ hom_iff.symm

instance (n : Nat) (x : Tab BarCell) : Decidable (tables.HasDim n x) :=
  inferInstanceAs (Decidable (Tab.cut dim false n x = x ∧
    ∀ m, m < n → Tab.cut dim false m x ≠ x))

theorem mul_eq_comp {k : Nat} {x y : Tab BarCell} (h : tables.tgt k x = tables.src k y) :
    tables.mul k x y = Tab.comp dim k x y := InfCat.mul_eq h

theorem hasDims : cells.HasDims tables := by
  constructor <;> decide +kernel

/-- **The diagram is drawn in the tables.** -/
theorem drawn : cells.Drawn tables := by
  refine Cells.drawn_of_dims hasDims ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  iterate 10 decide +kernel
  · rw [mul_eq_comp (by decide +kernel), mul_eq_comp (by decide +kernel)]
    decide +kernel
  · rw [mul_eq_comp (by decide +kernel), mul_eq_comp (by decide +kernel)]
    decide +kernel

/-! ## The table of an arrow -/

/-- The table of what stands in a column. -/
def colTab (f : Fin 3 → Tab BarCell) (l h : St → Tab BarCell) : Col → Tab BarCell
  | .e i => f i
  | .lo y => l y
  | .hi y => h y
  | .both y z => Tab.comp dim 1 (l y) (h z)

/-- The table of a bar `M` with something below and above it. -/
def barTab (b M a : Tab BarCell) : Tab BarCell := Tab.comp dim 1 (Tab.comp dim 1 b M) a

/-- The tables of the two bars with something below and above them. -/
def tabA (u v : Option St) : Tab BarCell :=
  barTab (Tab.comp dim 0 (cells.f 0) (orElse (cells.g 1) cells.r4 u)) cells.A
    (Tab.comp dim 0 (orElse (cells.f 1) cells.l2 v) (cells.g 2))
def tabB (u v : Option St) : Tab BarCell :=
  barTab (Tab.comp dim 0 (orElse (cells.f 1) cells.l1 u) (cells.g 0)) cells.B
    (Tab.comp dim 0 (cells.f 2) (orElse (cells.g 1) cells.r3 v))

/-- **The table of an arrow**, by a formula that can be calculated. -/
def tab : Arr → Tab BarCell
  | .pt i => cells.x i
  | .L c => colTab cells.f cells.l1 cells.l2 c
  | .R d => colTab cells.g cells.r4 cells.r3 d
  | .LR c d =>
      Tab.comp dim 0 (colTab cells.f cells.l1 cells.l2 c) (colTab cells.g cells.r4 cells.r3 d)
  | .A u v => tabA u v
  | .B u v => tabB u v
  | .AB => Tab.comp dim 2 (tabA (some .p) (some .p)) (tabB (some .p') (some .p'))

theorem mul_hom {k : Nat} {x y s t r : Tab BarCell} (hx : tables.Hom k x s t)
    (hy : tables.Hom k y t r) : tables.mul k x y = Tab.comp dim k x y :=
  mul_eq_comp (hx.tgt.trans hy.src.symm)

theorem col_tab {y0 y1 : Tab BarCell} {f : Fin 3 → Tab BarCell} {l h : St → Tab BarCell}
    (H : Column tables y0 y1 f l h) (c : Col) : Column.val tables f l h c = colTab f l h c := by
  cases c with
  | both x y => exact mul_hom (H.hl x) (H.hh y)
  | _ => rfl

theorem tower_tab {q1 q2 M : Tab BarCell} {qb qa below above : Option St → Tab BarCell}
    {mid : St → Tab BarCell} (S : Slab tables q1 q2 qb qa below mid above M) (u v : Option St) :
    tables.tower (below u) M (above v) = barTab (below u) M (above v) := by
  unfold tower barTab
  rw [mul_hom ((S.b1 u).mul S.M1) (S.a1 v), mul_hom (S.b1 u) S.M1]

/-- The value of an arrow in the tables is its table. -/
theorem val_eq_tab (t : Arr) : cells.val tables t = tab t := by
  have hA (u v : Option St) : cells.valA tables u v = tabA u v := by
    refine (tower_tab drawn.slabA u v).trans ?_
    unfold Cells.belowA Cells.aboveA tabA
    rw [mul_hom (drawn.L.hf 0) (drawn.R.low0 u), mul_hom (drawn.L.up0 v) (drawn.R.hf 2)]
  have hB (u v : Option St) : cells.valB tables u v = tabB u v := by
    refine (tower_tab drawn.slabB u v).trans ?_
    unfold Cells.belowB Cells.aboveB tabB
    rw [mul_hom (drawn.L.low0 u) (drawn.R.hf 0), mul_hom (drawn.L.hf 2) (drawn.R.up0 v)]
  cases t with
  | pt i => rfl
  | L c => exact col_tab drawn.L c
  | R d => exact col_tab drawn.R d
  | LR c d =>
    refine (mul_hom (drawn.L.val0 c) (drawn.R.val0 d)).trans ?_
    rw [col_tab drawn.L, col_tab drawn.R]; rfl
  | A u v => exact hA u v
  | B u v => exact hB u v
  | AB =>
    have h : (Arr.A (some .p) (some .p)).tgt 2 = (Arr.B (some .p') (some .p')).src 2 := rfl
    have h' := drawn.val_hom 2 (.B (some .p') (some .p'))
    rw [← h] at h'
    refine (mul_hom (drawn.val_hom 2 (.A (some .p) (some .p))) h').trans ?_
    exact congr (congrArg (Tab.comp dim 2) (hA _ _)) (hB _ _)

end BarCell

/-! ## Faces and composites in the tables -/

namespace Arr

open BarCell

/-- The source (`e = false`) or the target (`e = true`) one dimension lower. -/
def face (e : Bool) (t : Arr) : Arr := cond e (t.tgt (t.dim - 1)) (t.src (t.dim - 1))

theorem face_dim : ∀ (e : Bool) (t : Arr), 0 < t.dim → (t.face e).dim + 1 = t.dim := by
  decide +kernel

theorem face_face : ∀ (e : Bool) (t : Arr), 1 < t.dim →
    (t.face true).face e = (t.face false).face e := by decide +kernel

/-- In its own dimension the two halves of the table of an arrow agree. -/
theorem tab_eq : ∀ (t : Arr) (v : BarCell), v.dim = t.dim → tab t false v = tab t true v := by
  decide +kernel

/-- Above its own dimension the table of an arrow is zero. -/
theorem tab_gt : ∀ (t : Arr) (e : Bool) (v : BarCell), t.dim < v.dim → tab t e v = 0 := by
  decide +kernel

/-- Below its own dimension the table of an arrow is that of its faces. -/
theorem tab_lt : ∀ (t : Arr) (e : Bool) (v : BarCell), v.dim < t.dim →
    tab t e v = tab (t.face e) e v := by decide +kernel

theorem tab_cut {k : Nat} {s t : Arr} (h : s.tgt k = t.src k) :
    Tab.cut BarCell.dim true k (tab s) = Tab.cut BarCell.dim false k (tab t) := by
  have h₁ : Tab.cut BarCell.dim true k (cells.val tables s) = _ := (drawn.val_hom k s).tgt
  have h₂ : Tab.cut BarCell.dim false k (cells.val tables t) = _ := (drawn.val_hom k t).src
  rw [← val_eq_tab, ← val_eq_tab, h₁, h₂, h]

theorem tab_comp {k : Nat} {s t : Arr} (h : s.tgt k = t.src k) :
    tab (.comp k s t) = Tab.comp BarCell.dim k (tab s) (tab t) := by
  rw [← val_eq_tab, ← drawn.mul_val h, ← val_eq_tab, ← val_eq_tab]
  exact mul_eq_comp (by rw [drawn.tgt_val, drawn.src_val, h])

end Arr

end HenryConjecture641.Lib
