/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.Steiner.Relation

/-!
# The category of an augmented directed complex with a basis

Steiner's category `νK` (arXiv:math/0403237, Definitions 2.6 and 2.8): the arrows are the double
sequences `Cell`, `cut false k` and `cut true k` are the source and the target in dimension `k`, and
`comp k x y` agrees with `x` below dimension `k`, runs in dimension `k` from the source of `x` to
the target of `y`, and is the sum of `x` and `y` above dimension `k`. All axioms hold coefficient by
coefficient.
-/

set_option autoImplicit false

@[expose] public section

namespace HenryConjecture641.Lib

namespace DirCx

variable (K : DirCx)

/-! ### The boundary map -/

/-- The boundary of an integer combination `u` of basis elements, in all dimensions at once. -/
def bdz (u : K.B → ℤ) (a : K.B) : ℤ := ∑ b, u b * K.d b a

theorem dim_of_d_ne_zero {b a : K.B} (h : K.d b a ≠ 0) : K.dim a + 1 = K.dim b := by
  unfold d at h
  by_cases h1 : K.bd true b a = 0
  · refine K.bd_dim false b a fun h2 => h ?_
    rw [h1, h2, sub_self]
  · exact K.bd_dim true b a h1

theorem bdz_congr {u v : K.B → ℤ} {a : K.B} (h : ∀ b, K.dim a + 1 = K.dim b → u b = v b) :
    K.bdz u a = K.bdz v a := by
  unfold bdz
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hd : K.d b a = 0
  · rw [hd, mul_zero, mul_zero]
  · rw [h b (K.dim_of_d_ne_zero hd)]

theorem bdz_eq_zero {u : K.B → ℤ} {a : K.B} (h : ∀ b, K.dim a + 1 = K.dim b → u b = 0) :
    K.bdz u a = 0 := by
  rw [K.bdz_congr (v := fun _ => 0) h]
  simp only [bdz, zero_mul, Finset.sum_const_zero]

theorem bdz_add (u v : K.B → ℤ) (a : K.B) :
    K.bdz (fun b => u b + v b) a = K.bdz u a + K.bdz v a := by
  simp only [bdz, add_mul, Finset.sum_add_distrib]

theorem bdz_sub (u v : K.B → ℤ) (a : K.B) :
    K.bdz (fun b => u b - v b) a = K.bdz u a - K.bdz v a := by
  simp only [bdz, sub_mul, Finset.sum_sub_distrib]

theorem bdz_sum (m : K.B → ℤ) (u : K.B → K.B → ℤ) (a : K.B) :
    K.bdz (fun b => ∑ i, m i * u i b) a = ∑ i, m i * K.bdz (u i) a := by
  simp only [bdz, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem bdz_bdz (u : K.B → ℤ) (a : K.B) : K.bdz (K.bdz u) a = 0 := by
  have h : K.bdz (K.bdz u) a = ∑ c, u c * ∑ b, K.d c b * K.d b a := by
    simp only [bdz, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  rw [h]
  refine Finset.sum_eq_zero fun c _ => ?_
  have h0 : ∑ b, K.d c b * K.d b a = 0 := K.bd_bd c a
  rw [h0, mul_zero]

variable {K}

theorem Cell.bdz_eq (x : K.Cell) (e : Bool) (a : K.B) :
    K.bdz (fun b => (x.x e b : ℤ)) a = (x.x true a : ℤ) - x.x false a := x.bdry e a

/-! ### Source and target -/

variable (K) in
/-- Below `k` as before, in dimension `k` twice the half `e`, above `k` nothing. -/
def cutX (e : Bool) (k : ℕ) (x : Bool → K.B → ℕ) (e' : Bool) (a : K.B) : ℕ :=
  if K.dim a < k then x e' a else if K.dim a = k then x e a else 0

variable (K) in
/-- Below `k` as before, in dimension `k` from `x` to `y`, above `k` the sum. -/
def compX (k : ℕ) (x y : Bool → K.B → ℕ) : Bool → K.B → ℕ
  | true, a => if K.dim a < k then x true a else if K.dim a = k then y true a
      else x true a + y true a
  | false, a => if K.dim a < k then x false a else if K.dim a = k then x false a
      else x false a + y false a

theorem cutX_lt {e : Bool} {k : ℕ} (x : Bool → K.B → ℕ) (e' : Bool) {a : K.B} (h : K.dim a < k) :
    K.cutX e k x e' a = x e' a := ite_eq_left h

theorem cutX_eq {e : Bool} {k : ℕ} (x : Bool → K.B → ℕ) (e' : Bool) {a : K.B} (h : K.dim a = k) :
    K.cutX e k x e' a = x e a := by
  rw [cutX, ite_eq_right (by omega), ite_eq_left h]

theorem cutX_gt {e : Bool} {k : ℕ} (x : Bool → K.B → ℕ) (e' : Bool) {a : K.B} (h : k < K.dim a) :
    K.cutX e k x e' a = 0 := by
  rw [cutX, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem compX_lt {k : ℕ} (x y : Bool → K.B → ℕ) (e : Bool) {a : K.B} (h : K.dim a < k) :
    K.compX k x y e a = x e a := by
  cases e <;> rw [compX, ite_eq_left h]

theorem compX_false {k : ℕ} (x y : Bool → K.B → ℕ) {a : K.B} (h : K.dim a = k) :
    K.compX k x y false a = x false a := by
  rw [compX, ite_eq_right (by omega), ite_eq_left h]

theorem compX_true {k : ℕ} (x y : Bool → K.B → ℕ) {a : K.B} (h : K.dim a = k) :
    K.compX k x y true a = y true a := by
  rw [compX, ite_eq_right (by omega), ite_eq_left h]

theorem compX_gt {k : ℕ} (x y : Bool → K.B → ℕ) (e : Bool) {a : K.B} (h : k < K.dim a) :
    K.compX k x y e a = x e a + y e a := by
  cases e <;> rw [compX, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem dim_eq_zero_of_mem {b : K.B} (h : b ∈ Finset.univ.filter fun b => K.dim b = 0) :
    K.dim b = 0 := (Finset.mem_filter.1 h).2

namespace Cell

/-- The source (`e = false`) or the target (`e = true`) in dimension `k`. -/
def cut (e : Bool) (k : ℕ) (x : K.Cell) : K.Cell where
  x := K.cutX e k x.x
  aug e' := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · refine (Finset.sum_congr rfl fun b hb => ?_).trans (x.aug e)
      exact cutX_eq x.x e' (by rw [dim_eq_zero_of_mem hb, hk])
    · refine (Finset.sum_congr rfl fun b hb => ?_).trans (x.aug e')
      exact cutX_lt x.x e' (by rw [dim_eq_zero_of_mem hb]; exact hk)
  bdry e' a := by
    change K.bdz (fun b => (K.cutX e k x.x e' b : ℤ)) a = _
    rcases lt_trichotomy (K.dim a + 1) k with h | h | h
    · refine (K.bdz_congr (v := fun b => (x.x e' b : ℤ)) fun b hb => ?_).trans ?_
      · exact congrArg Nat.cast (cutX_lt x.x e' (by omega))
      · rw [cutX_lt x.x true (by omega), cutX_lt x.x false (by omega)]
        exact x.bdz_eq e' a
    · refine (K.bdz_congr (v := fun b => (x.x e b : ℤ)) fun b hb => ?_).trans ?_
      · exact congrArg Nat.cast (cutX_eq x.x e' (by omega))
      · rw [cutX_lt x.x true (by omega), cutX_lt x.x false (by omega)]
        exact x.bdz_eq e a
    · refine (K.bdz_eq_zero fun b hb => ?_).trans ?_
      · exact congrArg Nat.cast (cutX_gt x.x e' (by omega))
      · rcases Nat.lt_or_ge k (K.dim a) with hk | hk
        · rw [cutX_gt x.x true hk, cutX_gt x.x false hk, sub_self]
        · rw [cutX_eq x.x true (by omega), cutX_eq x.x false (by omega), sub_self]

/-- The condition for `x #_k y` to exist, coefficient by coefficient. -/
theorem glue_iff {k : ℕ} {x y : K.Cell} : cut true k x = cut false k y ↔
    ∀ a, (K.dim a < k → x.x true a = y.x true a ∧ x.x false a = y.x false a) ∧
      (K.dim a = k → x.x true a = y.x false a) := by
  constructor
  · intro h a
    have h1 : K.cutX true k x.x true a = K.cutX false k y.x true a :=
      congrFun (congrFun (congrArg Cell.x h) true) a
    have h2 : K.cutX true k x.x false a = K.cutX false k y.x false a :=
      congrFun (congrFun (congrArg Cell.x h) false) a
    simp only [cutX] at h1 h2
    split_ifs at h1 h2 <;> omega
  · intro h
    ext e a
    have := h a
    cases e <;> simp only [cut, cutX] <;> split_ifs <;> omega

/-- The composite `x #_k y`. -/
def comp (k : ℕ) (x y : K.Cell) (h : cut true k x = cut false k y) : K.Cell where
  x := K.compX k x.x y.x
  aug e := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · cases e
      · refine (Finset.sum_congr rfl fun b hb => ?_).trans (x.aug false)
        exact compX_false x.x y.x (by rw [dim_eq_zero_of_mem hb, hk])
      · refine (Finset.sum_congr rfl fun b hb => ?_).trans (y.aug true)
        exact compX_true x.x y.x (by rw [dim_eq_zero_of_mem hb, hk])
    · refine (Finset.sum_congr rfl fun b hb => ?_).trans (x.aug e)
      exact compX_lt x.x y.x e (by rw [dim_eq_zero_of_mem hb]; exact hk)
  bdry e a := by
    change K.bdz (fun b => (K.compX k x.x y.x e b : ℤ)) a = _
    have ga := glue_iff.1 h a
    rcases lt_trichotomy (K.dim a + 1) k with hk | hk | hk
    · refine (K.bdz_congr (v := fun b => (x.x e b : ℤ)) fun b hb => ?_).trans ?_
      · exact congrArg Nat.cast (compX_lt x.x y.x e (by omega))
      · rw [compX_lt x.x y.x true (by omega), compX_lt x.x y.x false (by omega)]
        exact x.bdz_eq e a
    · have ga' := ga.1 (by omega)
      rw [compX_lt x.x y.x true (by omega), compX_lt x.x y.x false (by omega)]
      cases e
      · refine (K.bdz_congr (v := fun b => (x.x false b : ℤ)) fun b hb => ?_).trans ?_
        · exact congrArg Nat.cast (compX_false x.x y.x (by omega))
        · exact x.bdz_eq false a
      · refine (K.bdz_congr (v := fun b => (y.x true b : ℤ)) fun b hb => ?_).trans ?_
        · exact congrArg Nat.cast (compX_true x.x y.x (by omega))
        · rw [y.bdz_eq, ga'.1, ga'.2]
    · refine (K.bdz_congr (v := fun b => (x.x e b : ℤ) + (y.x e b : ℤ)) fun b hb => ?_).trans ?_
      · exact (congrArg Nat.cast (compX_gt x.x y.x e (by omega))).trans (Nat.cast_add _ _)
      · rw [K.bdz_add, x.bdz_eq, y.bdz_eq]
        rcases Nat.lt_or_ge k (K.dim a) with hk' | hk'
        · rw [compX_gt x.x y.x true hk', compX_gt x.x y.x false hk']
          omega
        · have ga' := ga.2 (by omega)
          rw [compX_true x.x y.x (by omega), compX_false x.x y.x (by omega)]
          omega

/-! ### The coefficients of sources, targets and composites -/

theorem cut_lt {e : Bool} {k : ℕ} (x : K.Cell) (e' : Bool) {a : K.B} (h : K.dim a < k) :
    (cut e k x).x e' a = x.x e' a := cutX_lt x.x e' h

theorem cut_eq {e : Bool} {k : ℕ} (x : K.Cell) (e' : Bool) {a : K.B} (h : K.dim a = k) :
    (cut e k x).x e' a = x.x e a := cutX_eq x.x e' h

theorem cut_gt {e : Bool} {k : ℕ} (x : K.Cell) (e' : Bool) {a : K.B} (h : k < K.dim a) :
    (cut e k x).x e' a = 0 := cutX_gt x.x e' h

theorem comp_lt {k : ℕ} {x y : K.Cell} (h) (e : Bool) {a : K.B} (ha : K.dim a < k) :
    (comp k x y h).x e a = x.x e a := compX_lt x.x y.x e ha

theorem comp_false {k : ℕ} {x y : K.Cell} (h) {a : K.B} (ha : K.dim a = k) :
    (comp k x y h).x false a = x.x false a := compX_false x.x y.x ha

theorem comp_true {k : ℕ} {x y : K.Cell} (h) {a : K.B} (ha : K.dim a = k) :
    (comp k x y h).x true a = y.x true a := compX_true x.x y.x ha

theorem comp_gt {k : ℕ} {x y : K.Cell} (h) (e : Bool) {a : K.B} (ha : k < K.dim a) :
    (comp k x y h).x e a = x.x e a + y.x e a := compX_gt x.x y.x e ha

/-- If there is nothing above `a`, the two halves agree in `a`. -/
theorem halves_eq (x : K.Cell) (a : K.B) (h : ∀ b, K.dim a + 1 = K.dim b → x.x true b = 0) :
    x.x true a = x.x false a := by
  have h1 := x.bdz_eq true a
  rw [K.bdz_eq_zero fun b hb => by rw [h b hb, Nat.cast_zero]] at h1
  omega

/-! ### The axioms -/

theorem cut_cut_lt {e e' : Bool} {n m : ℕ} (x : K.Cell) (h : n < m) :
    cut e n (cut e' m x) = cut e n x := by
  ext i a
  simp only [cut, cutX]
  split_ifs <;> first | rfl | omega

theorem cut_cut_ge {e e' : Bool} {n m : ℕ} (x : K.Cell) (h : m ≤ n) :
    cut e n (cut e' m x) = cut e' m x := by
  ext i a
  simp only [cut, cutX]
  split_ifs <;> first | rfl | omega

theorem cut_comp_gt {e : Bool} {n k : ℕ} (x y : K.Cell) (h) (hk : n < k) :
    ∃ h', cut e k (comp n x y h) = comp n (cut e k x) (cut e k y) h' := by
  have h' : cut true n (cut e k x) = cut false n (cut e k y) := by
    rw [cut_cut_lt x hk, cut_cut_lt y hk, h]
  refine ⟨h', ?_⟩
  ext i a
  cases i <;> cases e <;> simp only [cut, cutX, comp, compX] <;> split_ifs <;> omega

theorem comp_assoc {n : ℕ} (x y z : K.Cell) (h₁ h₂ h₃ h₄) :
    comp n x (comp n y z h₁) h₂ = comp n (comp n x y h₃) z h₄ := by
  ext i a
  cases i <;> simp only [comp, compX] <;> split_ifs <;> omega

theorem comp_interchange {k n : ℕ} (x y z w : K.Cell) (h₁ h₂ h₃) (hk : k < n) : ∃ h₄ h₅ h₆,
    comp k (comp n x y h₁) (comp n z w h₂) h₃ = comp n (comp k x z h₄) (comp k y w h₅) h₆ := by
  have g₁ := glue_iff.1 h₁
  have g₂ := glue_iff.1 h₂
  have g₃ := glue_iff.1 h₃
  simp only [comp, compX] at g₃
  have h₄ : cut true k x = cut false k z := glue_iff.2 fun a => by
    have := g₁ a
    have := g₂ a
    have h3 := g₃ a
    split_ifs at h3 <;> omega
  have h₅ : cut true k y = cut false k w := glue_iff.2 fun a => by
    have := g₁ a
    have := g₂ a
    have h3 := g₃ a
    split_ifs at h3 <;> omega
  have h₆ : cut true n (comp k x z h₄) = cut false n (comp k y w h₅) := glue_iff.2 fun a => by
    have := g₁ a
    have := g₂ a
    have h3 := g₃ a
    simp only [comp, compX]
    split_ifs at h3 ⊢ <;> omega
  refine ⟨h₄, h₅, h₆, ?_⟩
  ext i a
  have := g₁ a
  have := g₂ a
  have h3 := g₃ a
  cases i <;> simp only [comp, compX] <;> split_ifs at h3 ⊢ <;> omega

end Cell

variable (K) in
/-- Every dimension is below this number. -/
def top : ℕ := Finset.univ.sup K.dim + 1

theorem dim_lt_top (a : K.B) : K.dim a < K.top :=
  Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ a))

variable (K) in
/-- **Steiner's category `νK`.** -/
def cat : InfCat K.Cell where
  src := Cell.cut false
  tgt := Cell.cut true
  comp := Cell.comp
  exists_dim x := by
    refine ⟨K.top, ?_, ?_⟩ <;>
    · ext e a
      exact Cell.cut_lt x e (dim_lt_top a)
  src_src_lt x h := Cell.cut_cut_lt x h
  src_tgt_lt x h := Cell.cut_cut_lt x h
  tgt_src_lt x h := Cell.cut_cut_lt x h
  tgt_tgt_lt x h := Cell.cut_cut_lt x h
  src_src_ge x h := Cell.cut_cut_ge x h
  src_tgt_ge x h := Cell.cut_cut_ge x h
  tgt_src_ge x h := Cell.cut_cut_ge x h
  tgt_tgt_ge x h := Cell.cut_cut_ge x h
  src_comp_self n x h := by
    ext i a
    cases i <;> simp only [Cell.cut, cutX, Cell.comp, compX] <;> split_ifs <;> omega
  comp_tgt_self n x h := by
    ext i a
    cases i <;> simp only [Cell.cut, cutX, Cell.comp, compX] <;> split_ifs <;> omega
  src_comp n x y h := by
    ext i a
    cases i <;> simp only [Cell.cut, cutX, Cell.comp, compX] <;> split_ifs <;> omega
  tgt_comp n x y h := by
    have g := Cell.glue_iff.1 h
    ext i a
    have := g a
    cases i <;> simp only [Cell.cut, cutX, Cell.comp, compX] <;> split_ifs <;> omega
  src_comp_gt x y h hk := Cell.cut_comp_gt x y h hk
  tgt_comp_gt x y h hk := Cell.cut_comp_gt x y h hk
  assoc n x y z h₁ h₂ := by
    have h₃ : Cell.cut true n x = Cell.cut false n y := by
      refine Cell.glue_iff.2 fun a => ?_
      have g₂ := Cell.glue_iff.1 h₂ a
      simp only [Cell.comp, compX] at g₂
      split_ifs at g₂ <;> omega
    have h₄ : Cell.cut true n (Cell.comp n x y h₃) = Cell.cut false n z := by
      refine Cell.glue_iff.2 fun a => ?_
      have g₁ := Cell.glue_iff.1 h₁ a
      have g₃ := Cell.glue_iff.1 h₃ a
      simp only [Cell.comp, compX]
      split_ifs <;> omega
    exact ⟨h₃, h₄, Cell.comp_assoc x y z h₁ h₂ h₃ h₄⟩
  assoc' n x y z h₃ h₄ := by
    have h₁ : Cell.cut true n y = Cell.cut false n z := by
      refine Cell.glue_iff.2 fun a => ?_
      have g₃ := Cell.glue_iff.1 h₃ a
      have g₄ := Cell.glue_iff.1 h₄ a
      simp only [Cell.comp, compX] at g₄
      split_ifs at g₄ <;> omega
    have h₂ : Cell.cut true n x = Cell.cut false n (Cell.comp n y z h₁) := by
      refine Cell.glue_iff.2 fun a => ?_
      have g₃ := Cell.glue_iff.1 h₃ a
      simp only [Cell.comp, compX]
      split_ifs <;> omega
    exact ⟨h₁, h₂, (Cell.comp_assoc x y z h₁ h₂ h₃ h₄).symm⟩
  interchange x y z w h₁ h₂ h₃ hk := Cell.comp_interchange x y z w h₁ h₂ h₃ hk

end DirCx

end HenryConjecture641.Lib
