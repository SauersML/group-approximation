import GroupApproximation.StrictCat.Cat
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Abel
import Mathlib.Tactic.SplitIfs

/-!
# The strict category with one arrow for each element of `A` in dimension `n`

Let `A` be an abelian group and `n` a natural number. The category `EM A n` without identities has
one arrow in each dimension below `n`, and one arrow for each element of `A` in each dimension from
`n` on. Source and target in a dimension from `n` on keep the element, those in a dimension below
`n` forget it. Composition in a direction below `n` adds the elements; two arrows that can be
composed in a direction from `n` on carry the same element, and so does their composite.

This is the textbook model of a category with a single abelian group in one dimension, in the
version without identities: where the textbook has the identities of an `n`-arrow, there is here
one arrow in each higher dimension. It is used only as a target: functors into it are cocycles.

The definition of a category is S. Henry, arXiv:1711.00744, Definition 1.1.1 and A.5.
-/

set_option autoImplicit false

open CategoryTheory

namespace Simpson

universe u

/-- An arrow of `EM A n`: its dimension, and an element of `A` that is zero below dimension `n`. -/
@[ext] structure EMCell (A : Type u) [AddCommGroup A] (n : ℕ) where
  dim : ℕ
  val : A
  low : dim < n → val = 0

namespace EMCell

variable {A : Type u} [AddCommGroup A] {n : ℕ}

/-- Source and target in dimension `k`; they agree. -/
def bd (k : ℕ) (x : EMCell A n) : EMCell A n where
  dim := min k x.dim
  val := if k < n then 0 else x.val
  low h := by
    split_ifs with hk
    · rfl
    · exact x.low (by omega)

/-- The composite in direction `k`. -/
def cp (k : ℕ) (x y : EMCell A n) : EMCell A n where
  dim := max x.dim y.dim
  val := if k < n then x.val + y.val else x.val
  low h := by
    have hx := x.low (by omega)
    have hy := y.low (by omega)
    split_ifs
    · rw [hx, hy, add_zero]
    · exact hx

theorem dim_bd (k : ℕ) (x : EMCell A n) : (bd k x).dim = min k x.dim := rfl

theorem dim_cp (k : ℕ) (x y : EMCell A n) : (cp k x y).dim = max x.dim y.dim := rfl

theorem val_bd_lt {k : ℕ} (hk : k < n) (x : EMCell A n) : (bd k x).val = 0 := if_pos hk

theorem val_bd_ge {k : ℕ} (hk : n ≤ k) (x : EMCell A n) : (bd k x).val = x.val :=
  if_neg (Nat.not_lt.mpr hk)

theorem val_cp_lt {k : ℕ} (hk : k < n) (x y : EMCell A n) :
    (cp k x y).val = x.val + y.val := if_pos hk

theorem val_cp_ge {k : ℕ} (hk : n ≤ k) (x y : EMCell A n) : (cp k x y).val = x.val :=
  if_neg (Nat.not_lt.mpr hk)

theorem bd_eq_iff {k : ℕ} {x y : EMCell A n} :
    bd k x = bd k y ↔ min k x.dim = min k y.dim ∧ (n ≤ k → x.val = y.val) := by
  constructor
  · intro h
    refine ⟨congrArg EMCell.dim h, fun hk => ?_⟩
    rw [← val_bd_ge hk x, ← val_bd_ge hk y, h]
  · rintro ⟨h, h'⟩
    refine EMCell.ext h ?_
    rcases Nat.lt_or_ge k n with hk | hk
    · rw [val_bd_lt hk, val_bd_lt hk]
    · rw [val_bd_ge hk, val_bd_ge hk, h' hk]

theorem bd_eq_self {k : ℕ} {x : EMCell A n} : bd k x = x ↔ x.dim ≤ k := by
  constructor
  · intro h
    have h' : min k x.dim = x.dim := congrArg EMCell.dim h
    omega
  · intro h
    refine EMCell.ext (Nat.min_eq_right h) ?_
    rcases Nat.lt_or_ge k n with hk | hk
    · rw [val_bd_lt hk, x.low (by omega)]
    · rw [val_bd_ge hk]

theorem bd_bd (k m : ℕ) (x : EMCell A n) : bd k (bd m x) = bd (min k m) x := by
  refine EMCell.ext (Nat.min_assoc k m x.dim).symm ?_
  rcases Nat.lt_or_ge k n with hk | hk
  · rw [val_bd_lt hk, val_bd_lt (by omega)]
  · rw [val_bd_ge hk]
    rcases Nat.lt_or_ge m n with hm | hm
    · rw [val_bd_lt hm, val_bd_lt (by omega)]
    · rw [val_bd_ge hm, val_bd_ge (by omega)]

theorem bd_bd_le {k m : ℕ} (h : k ≤ m) (x : EMCell A n) : bd k (bd m x) = bd k x := by
  rw [bd_bd, Nat.min_eq_left h]

theorem bd_bd_ge {k m : ℕ} (h : m ≤ k) (x : EMCell A n) : bd k (bd m x) = bd m x := by
  rw [bd_bd, Nat.min_eq_right h]

theorem bd_low {k m : ℕ} (hk : k ≤ m) {x y : EMCell A n} (h : bd m x = bd m y) :
    bd k x = bd k y := by
  rw [← bd_bd_le hk x, ← bd_bd_le hk y, h]

theorem bd_cp {k : ℕ} {x y : EMCell A n} (h : bd k x = bd k y) : bd k (cp k x y) = bd k x := by
  obtain ⟨h₁, -⟩ := bd_eq_iff.mp h
  refine bd_eq_iff.mpr ⟨?_, fun hk => val_cp_ge hk x y⟩
  rw [dim_cp]
  omega

theorem bd_cp_lt {k m : ℕ} (x y : EMCell A n) :
    bd m (cp k x y) = cp k (bd m x) (bd m y) := by
  refine EMCell.ext ?_ ?_
  · rw [dim_bd, dim_cp, dim_cp, dim_bd, dim_bd]
    omega
  · rcases Nat.lt_or_ge m n with hm | hm <;> rcases Nat.lt_or_ge k n with hk | hk
    · rw [val_bd_lt hm, val_cp_lt hk, val_bd_lt hm, val_bd_lt hm, add_zero]
    · rw [val_bd_lt hm, val_cp_ge hk, val_bd_lt hm]
    · rw [val_bd_ge hm, val_cp_lt hk, val_cp_lt hk, val_bd_ge hm, val_bd_ge hm]
    · rw [val_bd_ge hm, val_cp_ge hk, val_cp_ge hk, val_bd_ge hm]

theorem bd_cp_self (k : ℕ) (x : EMCell A n) : cp k (bd k x) x = x := by
  refine EMCell.ext ?_ ?_
  · rw [dim_cp, dim_bd]
    omega
  · rcases Nat.lt_or_ge k n with hk | hk
    · rw [val_cp_lt hk, val_bd_lt hk, zero_add]
    · rw [val_cp_ge hk, val_bd_ge hk]

theorem cp_bd_self (k : ℕ) (x : EMCell A n) : cp k x (bd k x) = x := by
  refine EMCell.ext ?_ ?_
  · rw [dim_cp, dim_bd]
    omega
  · rcases Nat.lt_or_ge k n with hk | hk
    · rw [val_cp_lt hk, val_bd_lt hk, add_zero]
    · rw [val_cp_ge hk]

theorem cp_assoc (k : ℕ) (x y z : EMCell A n) : cp k x (cp k y z) = cp k (cp k x y) z := by
  refine EMCell.ext (Nat.max_assoc x.dim y.dim z.dim).symm ?_
  rcases Nat.lt_or_ge k n with hk | hk
  · rw [val_cp_lt hk, val_cp_lt hk, val_cp_lt hk, val_cp_lt hk, add_assoc]
  · rw [val_cp_ge hk, val_cp_ge hk, val_cp_ge hk]

theorem cp_cp {k m : ℕ} (hkm : k < m) (x y z w : EMCell A n) :
    cp k (cp m x y) (cp m z w) = cp m (cp k x z) (cp k y w) := by
  refine EMCell.ext ?_ ?_
  · simp only [dim_cp]
    omega
  · rcases Nat.lt_or_ge m n with hm | hm
    · have hk : k < n := by omega
      rw [val_cp_lt hk, val_cp_lt hm, val_cp_lt hm, val_cp_lt hm, val_cp_lt hk, val_cp_lt hk]
      abel
    · rcases Nat.lt_or_ge k n with hk | hk
      · rw [val_cp_lt hk, val_cp_ge hm, val_cp_ge hm, val_cp_ge hm, val_cp_lt hk]
      · rw [val_cp_ge hk, val_cp_ge hm, val_cp_ge hm, val_cp_ge hk]

/-- The laws of a strict infinity-category. -/
def infCat (A : Type u) [AddCommGroup A] (n : ℕ) : InfCat (EMCell A n) where
  src := bd
  tgt := bd
  comp k x y _ := cp k x y
  exists_dim x := ⟨x.dim, bd_eq_self.mpr le_rfl, bd_eq_self.mpr le_rfl⟩
  src_src_lt x h := bd_bd_le h.le x
  src_tgt_lt x h := bd_bd_le h.le x
  tgt_src_lt x h := bd_bd_le h.le x
  tgt_tgt_lt x h := bd_bd_le h.le x
  src_src_ge x h := bd_bd_ge h x
  src_tgt_ge x h := bd_bd_ge h x
  tgt_src_ge x h := bd_bd_ge h x
  tgt_tgt_ge x h := bd_bd_ge h x
  src_comp_self k x _ := bd_cp_self k x
  comp_tgt_self k x _ := cp_bd_self k x
  src_comp _ _ _ h := bd_cp h
  tgt_comp _ _ _ h := (bd_cp h).trans h
  src_comp_gt {k m} x y h hk := by
    refine ⟨?_, bd_cp_lt x y⟩
    rw [bd_bd_le hk.le, bd_bd_le hk.le, h]
  tgt_comp_gt {k m} x y h hk := by
    refine ⟨?_, bd_cp_lt x y⟩
    rw [bd_bd_le hk.le, bd_bd_le hk.le, h]
  assoc k x y z h₁ h₂ := by
    have h₃ : bd k x = bd k y := h₂.trans (bd_cp h₁)
    exact ⟨h₃, ((bd_cp h₃).trans h₃).trans h₁, cp_assoc k x y z⟩
  assoc' k x y z h₃ h₄ := by
    have h₁ : bd k y = bd k z := ((bd_cp h₃).trans h₃).symm.trans h₄
    exact ⟨h₁, h₃.trans (bd_cp h₁).symm, (cp_assoc k x y z).symm⟩
  interchange {k m} x y z w h₁ h₂ h₃ hk := by
    have h₄ : bd k x = bd k z :=
      ((bd_low hk.le (bd_cp h₁)).symm.trans h₃).trans (bd_low hk.le (bd_cp h₂))
    have h₅ : bd k y = bd k w :=
      ((bd_low hk.le h₁).symm.trans h₄).trans (bd_low hk.le h₂)
    have h₆ : bd m (cp k x z) = bd m (cp k y w) := by
      have e₁ : bd m x = bd m y := h₁
      have e₂ : bd m z = bd m w := h₂
      rw [bd_cp_lt, bd_cp_lt, e₁, e₂]
    exact ⟨h₄, h₅, h₆, cp_cp hk x y z w⟩

theorem hasDim_iff {m : ℕ} {x : EMCell A n} : (infCat A n).HasDim m x ↔ x.dim = m := by
  constructor
  · rintro ⟨h, h'⟩
    have h₁ : x.dim ≤ m := bd_eq_self.mp h
    by_contra hne
    exact h' x.dim (by omega) (bd_eq_self.mpr le_rfl)
  · rintro rfl
    refine ⟨bd_eq_self.mpr le_rfl, fun l hl e => ?_⟩
    have h₁ : x.dim ≤ l := bd_eq_self.mp e
    omega

theorem nonUnital (A : Type u) [AddCommGroup A] (n : ℕ) : (infCat A n).NonUnital where
  src_dim k m x h hk := by
    rw [hasDim_iff] at h ⊢
    exact (congrArg (min k) h).trans (Nat.min_eq_left hk.le)
  tgt_dim k m x h hk := by
    rw [hasDim_iff] at h ⊢
    exact (congrArg (min k) h).trans (Nat.min_eq_left hk.le)
  comp_dim k l m x y h hx hy := by
    rw [hasDim_iff] at hx hy ⊢
    exact congrArg₂ max hx hy

end EMCell

/-- The strict category without identities that has a single abelian group `A`, in dimension `n`. -/
def EM (A : Type u) [AddCommGroup A] (n : ℕ) : NUCat.{u} :=
  ⟨EMCell A n, EMCell.infCat A n, EMCell.nonUnital A n⟩

namespace EM

/-! ### Dimensions in any category -/

theorem exists_hasDim {X : Type u} (C : InfCat X) (x : X) : ∃ m, C.HasDim m x := by
  classical
  have h : ∃ m, C.src m x = x := (C.exists_dim x).imp fun _ h => h.1
  exact ⟨Nat.find h, Nat.find_spec h, fun l hl => Nat.find_min h hl⟩

theorem hasDim_unique {X : Type u} (C : InfCat X) {l m : ℕ} {x : X} (h : C.HasDim l x)
    (h' : C.HasDim m x) : l = m := by
  rcases Nat.lt_trichotomy l m with hl | hl | hl
  · exact absurd h.1 (h'.2 l hl)
  · exact hl
  · exact absurd h'.1 (h.2 m hl)

theorem hasDim_of_map {C D : NUCat.{u}} (g : C ⟶ D) {m : ℕ} {x : C.carrier}
    (h : D.str.HasDim m (g.toFun x)) : C.str.HasDim m x := by
  obtain ⟨l, hl⟩ := exists_hasDim C.str x
  have e : l = m := hasDim_unique D.str (g.map_dim l x hl) h
  exact e ▸ hl

/-! ### Element and dimension of an arrow -/

variable {A : Type u} [AddCommGroup A] {n : ℕ}

/-- The element of `A` that belongs to an arrow of `EM A n`; it is zero below dimension `n`. -/
def val (x : (EM A n).carrier) : A := EMCell.val x

/-- The dimension of an arrow of `EM A n`. -/
def dim (x : (EM A n).carrier) : ℕ := EMCell.dim x

theorem ext {x y : (EM A n).carrier} (h : dim x = dim y) (h' : val x = val y) : x = y :=
  EMCell.ext h h'

/-- The arrow of dimension `m` with the element `v`. -/
def mk (m : ℕ) (v : A) (h : m < n → v = 0) : (EM A n).carrier := EMCell.mk m v h

theorem dim_mk (m : ℕ) (v : A) (h : m < n → v = 0) : dim (mk m v h) = m := rfl

theorem val_mk (m : ℕ) (v : A) (h : m < n → v = 0) : val (mk m v h) = v := rfl

theorem hasDim_iff {m : ℕ} {x : (EM A n).carrier} : (EM A n).str.HasDim m x ↔ dim x = m :=
  EMCell.hasDim_iff

theorem dim_src (k : ℕ) (x : (EM A n).carrier) :
    dim ((EM A n).str.src k x) = min k (dim x) := rfl

theorem val_src_lt {k : ℕ} (hk : k < n) (x : (EM A n).carrier) :
    val ((EM A n).str.src k x) = 0 := EMCell.val_bd_lt hk x

theorem val_eq_zero {x : (EM A n).carrier} (h : dim x < n) : val x = 0 := EMCell.low x h

theorem val_src {k : ℕ} (hk : n ≤ k) (x : (EM A n).carrier) :
    val ((EM A n).str.src k x) = val x := EMCell.val_bd_ge hk x

theorem val_tgt {k : ℕ} (hk : n ≤ k) (x : (EM A n).carrier) :
    val ((EM A n).str.tgt k x) = val x := EMCell.val_bd_ge hk x

theorem val_comp_lt {k : ℕ} (hk : k < n) (x y : (EM A n).carrier) (h) :
    val ((EM A n).str.comp k x y h) = val x + val y := EMCell.val_cp_lt hk x y

theorem val_comp_ge {k : ℕ} (hk : n ≤ k) (x y : (EM A n).carrier) (h) :
    val ((EM A n).str.comp k x y h) = val x := EMCell.val_cp_ge hk x y

section Functor

variable {C : NUCat.{u}} (g : C ⟶ EM A n)

/-- The element that a functor gives to an arrow. -/
def value (x : C.carrier) : A := val (g.toFun x)

theorem value_src {k : ℕ} (hk : n ≤ k) (x : C.carrier) :
    value g (C.str.src k x) = value g x := by
  unfold value
  rw [g.map_src, val_src hk]

theorem value_tgt {k : ℕ} (hk : n ≤ k) (x : C.carrier) :
    value g (C.str.tgt k x) = value g x := by
  unfold value
  rw [g.map_tgt, val_tgt hk]

theorem value_comp_lt {k : ℕ} (hk : k < n) (x y : C.carrier) (h) :
    value g (C.str.comp k x y h) = value g x + value g y := by
  obtain ⟨h', e⟩ := g.map_comp k x y h
  unfold value
  rw [e, val_comp_lt hk]

theorem value_comp_ge {k : ℕ} (hk : n ≤ k) (x y : C.carrier) (h) :
    value g (C.str.comp k x y h) = value g x := by
  obtain ⟨h', e⟩ := g.map_comp k x y h
  unfold value
  rw [e, val_comp_ge hk]

/-- Two arrows that can be composed in a direction from `n` on carry the same element. -/
theorem value_glue {k : ℕ} (hk : n ≤ k) {x y : C.carrier} (h : C.str.tgt k x = C.str.src k y) :
    value g x = value g y := by
  rw [← value_tgt g hk x, h, value_src g hk]

theorem dim_toFun {m : ℕ} {x : C.carrier} (h : C.str.HasDim m x) : dim (g.toFun x) = m :=
  hasDim_iff.mp (g.map_dim m x h)

theorem value_eq_zero {m : ℕ} {x : C.carrier} (h : C.str.HasDim m x) (hm : m < n) :
    value g x = 0 := val_eq_zero (by rw [dim_toFun g h]; exact hm)

end Functor

end EM

end Simpson
