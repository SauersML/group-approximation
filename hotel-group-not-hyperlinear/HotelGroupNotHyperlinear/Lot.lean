/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import HotelGroupNotHyperlinear.Matrices
public import HotelGroupNotHyperlinear.Models
public import HotelGroupNotHyperlinear.Games
public import HotelGroupNotHyperlinear.Rules
public import HotelGroupNotHyperlinear.Child

/-!
# Two are better than one

**Rows of three.**  Every member of a full symmetric list `Y` belongs to a generation, and `u*` belongs to the same generation as
`u`.  Let `m` be a matrix with `m = m*` and `|m| ≤ 1` that nearly commutes with the list: `|Y m - m Y| ≤ γ`.  Give a row
`b₁, b₂, b₃` of members of `Y` the weight `|b₁ b₂ b₃ m|²`.  All rows together weigh `|m|²`.  The rows in which `b₃` is later than both
`b₁` and `b₂` weigh at most `7/16 |m|² + 5 γ + 2 γ²` (`Crew.last_latest_le`).  For this take rows of four, `b₁, b₂, b₃, b₄`, with
`b₂ ≥ b₁` and `b₃ ≥ b₄`.  By the inequality of Cauchy and Schwarz they weigh at least `1/4 |m|²` (`Crew.quarter_le_four`), and the
later one of `b₂, b₃` is at least as late as both its neighbours.  `Crew.sel P A` is the weight of the members of the list `A` that
have the property `P`.

**Two parents and one opponent.**  Two parents live in the rooms `k` and `k'`, and an opponent lives in the room `i`.  All three are
drawn from copies of one full list `X`.  A product of the parents is one generation later than both of them.  So it loses only if
the opponent is later than both parents.

* `Silent.rowGain`: what the product gains against the opponent, with a matrix `m` between the parents;
* `Silent.gain_litter`: without the lamp `m` is `1`, with the lamp it is `x`, and each of these cases has half of the weight;
* `Silent.le_rowGain_one`, `Silent.le_rowGain_lamp`: if all three are drawn from one full list, the product gains at least `1/8`
  without the lamp, by the estimate for rows of three, and at least `0` with it;
* `Silent.exists_good_rooms`: on average over all rooms the gain is at least `1/16`.  So there are rooms `k, k'` that differ from `i`
  with a gain of at least `1/16 - 2/n`.

As the generations stop at `M`, a product can only draw against a member of the last generation.  This costs at most the
weight of the last generation.
-/

@[expose] public section

-- Some terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

/-! ## Rows of three -/

section

open Matrix

open scoped ComplexOrder

namespace HotelGroupNotHyperlinear.Proof.Crew

open Labels

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ} {ι κ κ' : Type*} [Fintype ι] [Fintype κ] [Fintype κ']

/-! ### The weight of a part of a list -/

open Classical in
/-- The weight of the members of a list that have the property `P`. -/
def sel (P : κ → Prop) (A : κ → Mat d) : ℝ := ∑ k, if P k then msq (A k) else 0

open Classical in
/-- The list with zeros in the place of the members without the property `P`. -/
def cut (P : κ → Prop) (Z : κ → Mat d) : κ → Mat d := fun k => if P k then Z k else 0

theorem cut_pos {P : κ → Prop} {Z : κ → Mat d} {k : κ} (h : P k) : cut P Z k = Z k := if_pos h

theorem cut_neg {P : κ → Prop} {Z : κ → Mat d} {k : κ} (h : ¬ P k) : cut P Z k = 0 := if_neg h

open Classical in
theorem term_nonneg (P : κ → Prop) (A : κ → Mat d) (k : κ) : 0 ≤ if P k then msq (A k) else 0 := by
  split_ifs
  · exact msq_nonneg _
  · exact le_rfl

theorem sel_nonneg (P : κ → Prop) (A : κ → Mat d) : 0 ≤ sel P A := Finset.sum_nonneg fun k _ => term_nonneg P A k

theorem lsq_cut (P : κ → Prop) (A : κ → Mat d) : lsq (cut P A) = sel P A := by
  unfold lsq sel
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hP : P k
  · rw [cut_pos hP, if_pos hP]
  · rw [cut_neg hP, if_neg hP, msq_zero]

theorem sel_congr {P Q : κ → Prop} {A B : κ → Mat d} (h : ∀ k, P k ↔ Q k) (h' : ∀ k, msq (A k) = msq (B k)) :
    sel P A = sel Q B := by
  unfold sel
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hP : P k
  · rw [if_pos hP, if_pos ((h k).1 hP), h' k]
  · rw [if_neg hP, if_neg fun hQ => hP ((h k).2 hQ)]

theorem lsq_eq_sel {P : κ → Prop} {A B : κ → Mat d} (h : ∀ k, P k → msq (B k) = msq (A k))
    (h' : ∀ k, ¬ P k → msq (B k) = 0) : lsq B = sel P A := by
  unfold lsq sel
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hP : P k
  · rw [if_pos hP, h k hP]
  · rw [if_neg hP, h' k hP]

theorem sel_mono {P Q : κ → Prop} (h : ∀ k, P k → Q k) (A : κ → Mat d) : sel P A ≤ sel Q A := by
  unfold sel
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hP : P k
  · rw [if_pos hP, if_pos (h k hP)]
  · rw [if_neg hP]
    exact term_nonneg Q A k

theorem sel_add_not (P : κ → Prop) (A : κ → Mat d) : sel P A + sel (fun k => ¬ P k) A = lsq A := by
  unfold sel lsq
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hP : P k
  · rw [if_pos hP, if_neg (not_not.2 hP), add_zero]
  · rw [if_neg hP, if_pos hP, zero_add]

theorem sel_le_lsq (P : κ → Prop) (A : κ → Mat d) : sel P A ≤ lsq A := by
  linarith [sel_add_not P A, sel_nonneg (fun k => ¬ P k) A]

theorem sel_le_add {P Q R : κ → Prop} (h : ∀ k, R k → P k ∨ Q k) (A : κ → Mat d) : sel R A ≤ sel P A + sel Q A := by
  unfold sel
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h1 := term_nonneg P A k
  have h2 := term_nonneg Q A k
  by_cases hR : R k
  · rw [if_pos hR]
    rcases h k hR with hP | hQ
    · rw [if_pos hP] at h1 ⊢
      linarith
    · rw [if_pos hQ] at h2 ⊢
      linarith
  · rw [if_neg hR]
    exact add_nonneg h1 h2

theorem sel_add_le {P Q R : κ → Prop} (h : ∀ k, P k → R k) (h' : ∀ k, Q k → R k) (hd : ∀ k, P k → ¬ Q k)
    (A : κ → Mat d) : sel P A + sel Q A ≤ sel R A := by
  unfold sel
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hP : P k
  · rw [if_pos hP, if_neg (hd k hP), if_pos (h k hP), add_zero]
  · rw [if_neg hP, zero_add]
    by_cases hQ : Q k
    · rw [if_pos hQ, if_pos (h' k hQ)]
    · rw [if_neg hQ]
      exact term_nonneg R A k

open Classical in
theorem sel_comp (f : κ ≃ κ') (P : κ' → Prop) (A : κ' → Mat d) :
    sel (fun k => P (f k)) (fun k => A (f k)) = sel P A := by
  unfold sel
  exact Equiv.sum_comp f fun k => if P k then msq (A k) else 0

/-- Lists that are close have nearly the same weights. -/
theorem sel_sub_le (P : κ → Prop) {A B : κ → Mat d} {r : ℝ} (hA : lnorm A ≤ 1) (hB : lnorm B ≤ 1)
    (h : lnorm (A - B) ≤ r) : sel P A ≤ sel P B + 2 * r := by
  have h1 := sum_abs_msq_sub_le A B
  have h2 : sel P A - sel P B ≤ ∑ k, |msq (A k) - msq (B k)| := by
    unfold sel
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hP : P k
    · rw [if_pos hP, if_pos hP]
      exact le_abs_self _
    · rw [if_neg hP, if_neg hP, sub_zero]
      exact abs_nonneg _
  have h3 : lnorm (A - B) * (lnorm A + lnorm B) ≤ r * 2 :=
    mul_le_mul h (by linarith) (add_nonneg (lnorm_nonneg _) (lnorm_nonneg _)) ((lnorm_nonneg _).trans h)
  linarith

/-- The first member of a row may be left out. -/
theorem sel_drop_first {X : ι → Mat d} (hX : gramR X = 1) (P : κ → Prop) (B : κ → Mat d) :
    sel (fun q : ι × κ => P q.2) (fun q => X q.1 * B q.2) = sel P B := by
  unfold sel
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hP : P k
  · simp only [if_pos hP]
    exact sum_msq_full hX (B k)
  · simp only [if_neg hP]
    exact Finset.sum_const_zero

/-- The last member of a row may be left out. -/
theorem sel_drop_last {X : ι → Mat d} (hX : gramL X = 1) (P : κ → Prop) (B : κ → Mat d) :
    sel (fun q : κ × ι => P q.1) (fun q => B q.1 * X q.2) = sel P B := by
  unfold sel
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hP : P k
  · simp only [if_pos hP]
    have h := lsq_mul_left (B k) X
    rw [hX, Matrix.mul_one, ← msq_eq_ntr'] at h
    exact h
  · simp only [if_neg hP]
    exact Finset.sum_const_zero

/-! ### A list and one more matrix -/

theorem gramR_posSemidef (Z : κ → Mat d) : (gramR Z).PosSemidef := by
  unfold gramR
  exact posSemidef_sum _ fun _ _ => posSemidef_conjTranspose_mul_self _

theorem gramR_cut (P : κ → Prop) (Z : κ → Mat d) : gramR (cut P Z) + gramR (cut (fun k => ¬ P k) Z) = gramR Z := by
  unfold gramR
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hP : P k
  · rw [cut_pos hP, cut_neg (P := fun k => ¬ P k) (not_not.2 hP), Matrix.mul_zero, add_zero]
  · rw [cut_neg hP, cut_pos (P := fun k => ¬ P k) hP, Matrix.mul_zero, zero_add]

theorem ladj_cut (P : κ → Prop) (Z : κ → Mat d) : ladj (cut P Z) = cut P (ladj Z) := by
  funext k
  show (cut P Z k)ᴴ = cut P (ladj Z) k
  by_cases hP : P k
  · rw [cut_pos hP, cut_pos hP]
    rfl
  · rw [cut_neg hP, cut_neg hP, conjTranspose_zero]

/-- A part of a bounded list is bounded. -/
theorem bdd_cut (P : κ → Prop) {Z : κ → Mat d} (hZ : Bdd Z) : Bdd (cut P Z) := by
  have h : ∀ W : κ → Mat d, (1 - gramR W).PosSemidef → (1 - gramR (cut P W)).PosSemidef := fun W hW => by
    have e : 1 - gramR (cut P W) = (1 - gramR W) + gramR (cut (fun k => ¬ P k) W) := by
      rw [← gramR_cut P W]
      abel
    rw [e]
    exact hW.add (gramR_posSemidef _)
  refine ⟨h Z hZ.1, ?_⟩
  rw [← gramR_ladj, ladj_cut]
  refine h (ladj Z) ?_
  rw [gramR_ladj]
  exact hZ.2

theorem lnorm_cut_le (P : κ → Prop) (A : κ → Mat d) : lnorm (cut P A) ≤ lnorm A := by
  refine Real.sqrt_le_sqrt ?_
  rw [lsq_cut]
  exact sel_le_lsq P A

theorem lnorm_mul_right_le {Z : κ → Mat d} (hZ : Bdd Z) (m : Mat d) : lnorm (fun k => Z k * m) ≤ mnorm m :=
  Real.sqrt_le_sqrt (lsq_mul_right_le m hZ.1)

theorem lnorm_mul_left_le {Z : κ → Mat d} (hZ : Bdd Z) (m : Mat d) : lnorm (fun k => m * Z k) ≤ mnorm m :=
  Real.sqrt_le_sqrt (lsq_mul_left_le m hZ.2)

theorem lsq_full_mul {Z : κ → Mat d} (hZ : gramR Z = 1) (m : Mat d) : lsq (fun k => Z k * m) = msq m := by
  rw [lsq_mul_right, hZ, Matrix.mul_one, ← msq_eq_ntr]

theorem gramR_mul_right (Z : κ → Mat d) (m : Mat d) : gramR (fun k => Z k * m) = mᴴ * gramR Z * m := by
  unfold gramR
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem msq_sub_eq (x y : Mat d) : msq (x - y) = msq x + msq y - 2 * ntr (xᴴ * y) := by
  have h : ntr (yᴴ * x) = ntr (xᴴ * y) := by
    rw [← ntr_conjTranspose (xᴴ * y), conjTranspose_mul, conjTranspose_conjTranspose]
  rw [msq_eq_ntr (x - y), msq_eq_ntr x, msq_eq_ntr y, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    map_sub, map_sub, map_sub, h]
  ring

/-- How far a list is from commuting with `m`. -/
def comm (m : Mat d) (Z : κ → Mat d) : κ → Mat d := fun k => Z k * m - m * Z k

theorem lnorm_comm_lmul_le {Z : κ → Mat d} {Y : ι → Mat d} (hZ : Bdd Z) (hY : Bdd Y) {m : Mat d} {a b : ℝ}
    (h1 : lnorm (comm m Z) ≤ a) (h2 : lnorm (comm m Y) ≤ b) : lnorm (comm m (lmul Z Y)) ≤ a + b := by
  have e : comm m (lmul Z Y) = lmul (comm m Z) Y + lmul Z (comm m Y) := by
    funext q
    show Z q.1 * Y q.2 * m - m * (Z q.1 * Y q.2)
      = (Z q.1 * m - m * Z q.1) * Y q.2 + Z q.1 * (Y q.2 * m - m * Y q.2)
    noncomm_ring
  rw [e]
  exact (lnorm_add_le _ _).trans
    (add_le_add ((lnorm_lmul_le_left _ hY).trans h1) ((lnorm_lmul_le_right _ hZ).trans h2))

theorem comm_cut (P : κ → Prop) (m : Mat d) (Z : κ → Mat d) : comm m (cut P Z) = cut P (comm m Z) := by
  funext k
  show cut P Z k * m - m * cut P Z k = cut P (comm m Z) k
  by_cases hP : P k
  · rw [cut_pos hP, cut_pos hP]
    rfl
  · rw [cut_neg hP, cut_neg hP, Matrix.zero_mul, Matrix.mul_zero, sub_zero]

/-- What nearly commutes with a bounded list nearly commutes with its marginal. -/
theorem mnorm_comm_gramR_le {W : κ → Mat d} (hW : Bdd W) {m : Mat d} (hm : mᴴ = m) {a : ℝ} (h : lnorm (comm m W) ≤ a) :
    mnorm (m * gramR W - gramR W * m) ≤ 2 * a := by
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ k, (W k)ᴴ * comm m W k := ⟨_, rfl⟩
  have h1 : mnorm T ≤ a := by
    refine le_trans ?_ h
    rw [hT]
    exact Real.sqrt_le_sqrt (msq_sum_mul_le (comm m W) hW.1)
  have e1 : T = gramR W * m - ∑ k, (W k)ᴴ * m * W k := by
    rw [hT, gramR, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    show (W k)ᴴ * (W k * m - m * W k) = _
    rw [Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc]
  have e2 : (gramR W)ᴴ = gramR W := (gramR_posSemidef W).isHermitian
  have e3 : (∑ k, (W k)ᴴ * m * W k)ᴴ = ∑ k, (W k)ᴴ * m * W k := by
    rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hm, Matrix.mul_assoc]
  have e4 : m * gramR W - gramR W * m = Tᴴ - T := by
    rw [e1, conjTranspose_sub, conjTranspose_mul, e2, e3, hm]
    abel
  have h2 := mnorm_sub_le Tᴴ 0 T
  rw [sub_zero, zero_sub, mnorm_conjTranspose] at h2
  have h3 : mnorm (-T) = mnorm T := by rw [mnorm, mnorm, msq_eq_ntr, msq_eq_ntr, conjTranspose_neg, neg_mul_neg]
  rw [h3] at h2
  rw [e4]
  linarith

/-! ### Generations -/

/-- A full list whose members have generations.  The adjoint of the member `i` is the member `e i`, of the same
generation. -/
structure Gens {Λ : Type*} (Y : ι → Mat d) (l : ι → Λ) (e : ι ≃ ι) : Prop where
  full : Full Y
  star : ∀ i, Y (e i) = (Y i)ᴴ
  lab : ∀ i, l (e i) = l i

/-- Rows of two and of three members, and `m` at the end. -/
def row2 (Y : ι → Mat d) (m : Mat d) (q : ι × ι) : Mat d := Y q.1 * Y q.2 * m

@[inherit_doc row2]
def row3 (Y : ι → Mat d) (m : Mat d) (q : (ι × ι) × ι) : Mat d := Y q.1.1 * Y q.1.2 * Y q.2 * m

/-- Reading backwards. -/
def back2 (e : ι ≃ ι) : ι × ι ≃ ι × ι where
  toFun q := (e q.2, e q.1)
  invFun q := (e.symm q.2, e.symm q.1)
  left_inv q := by simp
  right_inv q := by simp

@[inherit_doc back2]
def back3 (e : ι ≃ ι) : (ι × ι) × ι ≃ (ι × ι) × ι where
  toFun q := ((e q.2, e q.1.2), e q.1.1)
  invFun q := ((e.symm q.2, e.symm q.1.2), e.symm q.1.1)
  left_inv q := by simp
  right_inv q := by simp

section rows

variable {Λ : Type*} [LinearOrder Λ] {Y : ι → Mat d} {l : ι → Λ} {e : ι ≃ ι} {m : Mat d} {γ : ℝ}
  (hY : Gens Y l e) (hm : mᴴ = m) (hm1 : mnorm m ≤ 1) (hγ : lnorm (comm m Y) ≤ γ)

include hY

theorem full_two : Full (lmul Y Y) := hY.full.lmul hY.full

theorem full_three : Full (lmul (lmul Y Y) Y) := (full_two hY).lmul hY.full

theorem lsq_row2 : lsq (row2 Y m) = msq m := lsq_full_mul (full_two hY).1 m

theorem lsq_row3 : lsq (row3 Y m) = msq m := lsq_full_mul (full_three hY).1 m

include hm1

theorem lnorm_row2_le : lnorm (row2 Y m) ≤ 1 := (lnorm_mul_right_le (full_two hY).bdd m).trans hm1

theorem lnorm_row3_le : lnorm (row3 Y m) ≤ 1 := (lnorm_mul_right_le (full_three hY).bdd m).trans hm1

include hm hγ

/-- Rows of two may be read backwards. -/
theorem rev_two (P : Λ → Λ → Prop) : sel (fun q : ι × ι => P (l q.1) (l q.2)) (row2 Y m)
    ≤ sel (fun q : ι × ι => P (l q.2) (l q.1)) (row2 Y m) + 4 * γ := by
  have h1 : lnorm (row2 Y m - fun q => m * lmul Y Y q) ≤ γ + γ :=
    lnorm_comm_lmul_le hY.full.bdd hY.full.bdd hγ hγ
  have h2 := sel_sub_le (fun q : ι × ι => P (l q.1) (l q.2)) (lnorm_row2_le hY hm1)
    ((lnorm_mul_left_le (full_two hY).bdd m).trans hm1) h1
  have h3 : sel (fun q : ι × ι => P (l q.1) (l q.2)) (fun q => m * lmul Y Y q)
      = sel (fun q : ι × ι => P (l q.2) (l q.1)) (row2 Y m) := by
    rw [← sel_comp (back2 e) (fun q : ι × ι => P (l q.2) (l q.1)) (row2 Y m)]
    refine sel_congr (fun q => ?_) fun q => ?_
    · show P (l q.1) (l q.2) ↔ P (l (e q.1)) (l (e q.2))
      rw [hY.lab, hY.lab]
    · show msq (m * (Y q.1 * Y q.2)) = msq (Y (e q.2) * Y (e q.1) * m)
      rw [hY.star, hY.star, ← msq_conjTranspose, conjTranspose_mul, conjTranspose_mul, hm]
  rw [h3] at h2
  linarith

/-- Rows of three may be read backwards. -/
theorem rev_three (P : Λ → Λ → Λ → Prop) : sel (fun q : (ι × ι) × ι => P (l q.1.1) (l q.1.2) (l q.2)) (row3 Y m)
    ≤ sel (fun q : (ι × ι) × ι => P (l q.2) (l q.1.2) (l q.1.1)) (row3 Y m) + 6 * γ := by
  have h1 : lnorm (row3 Y m - fun q => m * lmul (lmul Y Y) Y q) ≤ γ + γ + γ :=
    lnorm_comm_lmul_le (full_two hY).bdd hY.full.bdd (lnorm_comm_lmul_le hY.full.bdd hY.full.bdd hγ hγ) hγ
  have h2 := sel_sub_le (fun q : (ι × ι) × ι => P (l q.1.1) (l q.1.2) (l q.2)) (lnorm_row3_le hY hm1)
    ((lnorm_mul_left_le (full_three hY).bdd m).trans hm1) h1
  have h3 : sel (fun q : (ι × ι) × ι => P (l q.1.1) (l q.1.2) (l q.2)) (fun q => m * lmul (lmul Y Y) Y q)
      = sel (fun q : (ι × ι) × ι => P (l q.2) (l q.1.2) (l q.1.1)) (row3 Y m) := by
    rw [← sel_comp (back3 e) (fun q : (ι × ι) × ι => P (l q.2) (l q.1.2) (l q.1.1)) (row3 Y m)]
    refine sel_congr (fun q => ?_) fun q => ?_
    · show P (l q.1.1) (l q.1.2) (l q.2) ↔ P (l (e q.1.1)) (l (e q.1.2)) (l (e q.2))
      rw [hY.lab, hY.lab, hY.lab]
    · show msq (m * (Y q.1.1 * Y q.1.2 * Y q.2)) = msq (Y (e q.2) * Y (e q.1.2) * Y (e q.1.1) * m)
      rw [hY.star, hY.star, hY.star, ← msq_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, hm]
      simp only [Matrix.mul_assoc]
  rw [h3] at h2
  linarith

/-- In a row of two, each member is at least as late as the other one half of the time. -/
theorem half_le_two : 1 / 2 * msq m - 2 * γ ≤ sel (fun q : ι × ι => l q.2 ≤ l q.1) (row2 Y m) := by
  have h1 := sel_add_not (fun q : ι × ι => l q.2 ≤ l q.1) (row2 Y m)
  rw [lsq_row2 hY] at h1
  have h2 := rev_two hY hm hm1 hγ fun a b => ¬ b ≤ a
  have h3 := sel_mono (P := fun q : ι × ι => ¬ l q.1 ≤ l q.2) (Q := fun q => l q.2 ≤ l q.1)
    (fun q hq => (not_le.1 hq).le) (row2 Y m)
  linarith

theorem half_le_two' : 1 / 2 * msq m - 2 * γ ≤ sel (fun q : ι × ι => l q.1 ≤ l q.2) (row2 Y m) := by
  have h1 := sel_add_not (fun q : ι × ι => l q.1 ≤ l q.2) (row2 Y m)
  rw [lsq_row2 hY] at h1
  have h2 := rev_two hY hm hm1 hγ fun a b => ¬ a ≤ b
  have h3 := sel_mono (P := fun q : ι × ι => ¬ l q.2 ≤ l q.1) (Q := fun q => l q.1 ≤ l q.2)
    (fun q hq => (not_le.1 hq).le) (row2 Y m)
  linarith

/-! ### Rows of four -/

omit hm hm1 hγ

/-- The rows `b₁, b₂, b₃, b₄` with `b₂ ≥ b₁` and `b₃ ≥ b₄`, with `m` in the middle. -/
theorem four_eq : lsq (lmul (fun p => cut (fun q : ι × ι => l q.1 ≤ l q.2) (lmul Y Y) p * m)
      (ladj (cut (fun q : ι × ι => l q.1 ≤ l q.2) (lmul Y Y))))
    = sel (fun q : (ι × ι) × (ι × ι) => l q.1.1 ≤ l q.1.2 ∧ l q.2.2 ≤ l q.2.1)
        (fun q => Y q.1.1 * Y q.1.2 * m * (Y q.2.1 * Y q.2.2)) := by
  rw [← sel_comp ((Equiv.refl (ι × ι)).prodCongr (back2 e))
    (fun q : (ι × ι) × (ι × ι) => l q.1.1 ≤ l q.1.2 ∧ l q.2.2 ≤ l q.2.1)
    (fun q => Y q.1.1 * Y q.1.2 * m * (Y q.2.1 * Y q.2.2))]
  refine lsq_eq_sel (fun q hq => ?_) fun q hq => ?_
  · have h : l q.1.1 ≤ l q.1.2 ∧ l (e q.2.1) ≤ l (e q.2.2) := hq
    rw [hY.lab, hY.lab] at h
    show msq (cut (fun q : ι × ι => l q.1 ≤ l q.2) (lmul Y Y) q.1 * m
        * (cut (fun q : ι × ι => l q.1 ≤ l q.2) (lmul Y Y) q.2)ᴴ)
      = msq (Y q.1.1 * Y q.1.2 * m * (Y (e q.2.2) * Y (e q.2.1)))
    rw [hY.star, hY.star, cut_pos (P := fun q : ι × ι => l q.1 ≤ l q.2) h.1,
      cut_pos (P := fun q : ι × ι => l q.1 ≤ l q.2) h.2]
    show msq (Y q.1.1 * Y q.1.2 * m * (Y q.2.1 * Y q.2.2)ᴴ) = _
    rw [conjTranspose_mul]
  · have h : ¬ (l q.1.1 ≤ l q.1.2 ∧ l q.2.1 ≤ l q.2.2) := fun h => hq (by
      show l q.1.1 ≤ l q.1.2 ∧ l (e q.2.1) ≤ l (e q.2.2)
      rw [hY.lab, hY.lab]
      exact h)
    show msq (cut (fun q : ι × ι => l q.1 ≤ l q.2) (lmul Y Y) q.1 * m
        * (cut (fun q : ι × ι => l q.1 ≤ l q.2) (lmul Y Y) q.2)ᴴ) = 0
    rcases not_and_or.1 h with h1 | h1
    · rw [cut_neg (P := fun q : ι × ι => l q.1 ≤ l q.2) h1, Matrix.zero_mul, Matrix.zero_mul, msq_zero]
    · rw [cut_neg (P := fun q : ι × ι => l q.1 ≤ l q.2) h1, conjTranspose_zero, Matrix.mul_zero, msq_zero]

include hm hm1 hγ

/-- **Cauchy and Schwarz:** these rows weigh at least `1/4 |m|²`. -/
theorem quarter_le_four : 1 / 4 * msq m - 2 * γ - 8 * γ ^ 2
    ≤ sel (fun q : (ι × ι) × (ι × ι) => l q.1.1 ≤ l q.1.2 ∧ l q.2.2 ≤ l q.2.1)
        (fun q => Y q.1.1 * Y q.1.2 * m * (Y q.2.1 * Y q.2.2)) := by
  rw [← four_eq hY]
  obtain ⟨W, hW⟩ : ∃ W, W = cut (fun q : ι × ι => l q.1 ≤ l q.2) (lmul Y Y) := ⟨_, rfl⟩
  have hWB : Bdd W := by
    rw [hW]
    exact bdd_cut _ (full_two hY).bdd
  have hc : lnorm (comm m W) ≤ γ + γ := by
    rw [hW, comm_cut]
    exact (lnorm_cut_le _ _).trans (lnorm_comm_lmul_le hY.full.bdd hY.full.bdd hγ hγ)
  have h1 : 1 / 2 * msq m - 2 * γ ≤ ntr (m * gramR W * m) := by
    have h := half_le_two' hY hm hm1 hγ
    have e1 : sel (fun q : ι × ι => l q.1 ≤ l q.2) (row2 Y m) = lsq fun p => W p * m := by
      rw [← lsq_cut, hW]
      unfold lsq
      refine Finset.sum_congr rfl fun q _ => ?_
      show msq (cut (fun q : ι × ι => l q.1 ≤ l q.2) (row2 Y m) q)
        = msq (cut (fun q : ι × ι => l q.1 ≤ l q.2) (lmul Y Y) q * m)
      by_cases h1 : l q.1 ≤ l q.2
      · rw [cut_pos (P := fun q : ι × ι => l q.1 ≤ l q.2) h1, cut_pos (P := fun q : ι × ι => l q.1 ≤ l q.2) h1]
        rfl
      · rw [cut_neg (P := fun q : ι × ι => l q.1 ≤ l q.2) h1, cut_neg (P := fun q : ι × ι => l q.1 ≤ l q.2) h1,
          Matrix.zero_mul]
    rw [e1, lsq_mul_right, hm] at h
    exact h
  rw [← hW, lsq_lmul, gramR_mul_right, gramL_ladj, hm]
  have h2 := mnorm_comm_gramR_le hWB hm hc
  have hR : (gramR W)ᴴ = gramR W := (gramR_posSemidef W).isHermitian
  obtain ⟨R, hRe⟩ : ∃ R, R = gramR W := ⟨_, rfl⟩
  rw [← hRe] at h1 h2 hR ⊢
  have e1 : (m * R)ᴴ = R * m := by rw [conjTranspose_mul, hm, hR]
  have e2 : (R * m)ᴴ = m * R := by rw [conjTranspose_mul, hm, hR]
  -- the two orders of `m` and `R`
  have h3 := msq_sub_eq (m * R) (R * m)
  have e3 : msq (m * R) = msq (R * m) := by rw [← msq_conjTranspose, e1]
  have e4 : ntr ((m * R)ᴴ * (R * m)) = ntr (m * R * m * R) := by
    rw [e1, ntr_mul_comm (m * R * m) R]
    simp only [Matrix.mul_assoc]
  rw [e3, e4] at h3
  -- `R m` is not much shorter than its part along `m`
  have h4 := msq_sub_eq (R * m) ((1 / 2 : ℝ) • m)
  have e5 : ntr ((R * m)ᴴ * ((1 / 2 : ℝ) • m)) = 1 / 2 * ntr (m * R * m) := by
    rw [e2, Matrix.mul_smul, map_smul, smul_eq_mul]
  have e6 : (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
  rw [e5, msq_real_smul, e6] at h4
  have h5 := msq_nonneg (R * m - (1 / 2 : ℝ) • m)
  have h6 : msq (m * R - R * m) ≤ (2 * (γ + γ)) ^ 2 := by
    rw [← mnorm_sq]
    exact pow_le_pow_left₀ (mnorm_nonneg _) h2 2
  have h7 : (2 * (γ + γ)) ^ 2 = 16 * γ ^ 2 := by ring
  rw [h7] at h6
  linarith

/-- In such a row the later one of `b₂, b₃` is at least as late as both its neighbours. -/
theorem four_le : sel (fun q : (ι × ι) × (ι × ι) => l q.1.1 ≤ l q.1.2 ∧ l q.2.2 ≤ l q.2.1)
        (fun q => Y q.1.1 * Y q.1.2 * m * (Y q.2.1 * Y q.2.2))
    ≤ 2 * sel (fun q : (ι × ι) × ι => l q.1.1 ≤ l q.1.2 ∧ l q.2 ≤ l q.1.2) (row3 Y m) + 6 * γ := by
  obtain ⟨F, hF⟩ : ∃ F : (ι × ι) × (ι × ι) → Mat d, F = fun q => Y q.1.1 * Y q.1.2 * m * (Y q.2.1 * Y q.2.2) := ⟨_, rfl⟩
  rw [← hF]
  have h1 := sel_le_add (P := fun q : (ι × ι) × (ι × ι) => l q.1.1 ≤ l q.1.2 ∧ l q.2.1 ≤ l q.1.2)
    (Q := fun q => l q.1.2 ≤ l q.2.1 ∧ l q.2.2 ≤ l q.2.1)
    (R := fun q => l q.1.1 ≤ l q.1.2 ∧ l q.2.2 ≤ l q.2.1)
    (fun q hq => (le_total (l q.2.1) (l q.1.2)).imp (fun h => ⟨hq.1, h⟩) fun h => ⟨h, hq.2⟩) F
  -- leave out the last member
  have h2 : sel (fun q : (ι × ι) × (ι × ι) => l q.1.1 ≤ l q.1.2 ∧ l q.2.1 ≤ l q.1.2) F
      = sel (fun q : (ι × ι) × ι => l q.1.1 ≤ l q.1.2 ∧ l q.2 ≤ l q.1.2) (lmul (row2 Y m) Y) := by
    rw [← sel_drop_last hY.full.2 (fun q : (ι × ι) × ι => l q.1.1 ≤ l q.1.2 ∧ l q.2 ≤ l q.1.2) (lmul (row2 Y m) Y),
      ← sel_comp (Equiv.prodAssoc (ι × ι) ι ι).symm
        (fun q : ((ι × ι) × ι) × ι => l q.1.1.1 ≤ l q.1.1.2 ∧ l q.1.2 ≤ l q.1.1.2)
        (fun q => lmul (row2 Y m) Y q.1 * Y q.2)]
    refine sel_congr (fun q => Iff.rfl) fun q => ?_
    rw [hF]
    show msq (Y q.1.1 * Y q.1.2 * m * (Y q.2.1 * Y q.2.2)) = msq (Y q.1.1 * Y q.1.2 * m * Y q.2.1 * Y q.2.2)
    rw [Matrix.mul_assoc (Y q.1.1 * Y q.1.2 * m)]
  -- leave out the first member
  have h3 : sel (fun q : (ι × ι) × (ι × ι) => l q.1.2 ≤ l q.2.1 ∧ l q.2.2 ≤ l q.2.1) F
      = sel (fun q : (ι × ι) × ι => l q.1.1 ≤ l q.1.2 ∧ l q.2 ≤ l q.1.2)
          (fun q => Y q.1.1 * (m * (Y q.1.2 * Y q.2))) := by
    have e1 : sel (fun q : (ι × ι) × ι => l q.1.1 ≤ l q.1.2 ∧ l q.2 ≤ l q.1.2)
          (fun q => Y q.1.1 * (m * (Y q.1.2 * Y q.2)))
        = sel (fun q : ι × (ι × ι) => l q.1 ≤ l q.2.1 ∧ l q.2.2 ≤ l q.2.1)
          (fun q => Y q.1 * (m * (Y q.2.1 * Y q.2.2))) :=
      sel_comp (Equiv.prodAssoc ι ι ι) (fun q : ι × (ι × ι) => l q.1 ≤ l q.2.1 ∧ l q.2.2 ≤ l q.2.1)
        (fun q => Y q.1 * (m * (Y q.2.1 * Y q.2.2)))
    rw [e1, ← sel_drop_first hY.full.1 (fun q : ι × (ι × ι) => l q.1 ≤ l q.2.1 ∧ l q.2.2 ≤ l q.2.1)
        (fun q => Y q.1 * (m * (Y q.2.1 * Y q.2.2))),
      ← sel_comp (Equiv.prodAssoc ι ι (ι × ι))
        (fun q : ι × (ι × (ι × ι)) => l q.2.1 ≤ l q.2.2.1 ∧ l q.2.2.2 ≤ l q.2.2.1)
        (fun q => Y q.1 * (Y q.2.1 * (m * (Y q.2.2.1 * Y q.2.2.2))))]
    refine sel_congr (fun q => Iff.rfl) fun q => ?_
    rw [hF]
    show msq (Y q.1.1 * Y q.1.2 * m * (Y q.2.1 * Y q.2.2)) = msq (Y q.1.1 * (Y q.1.2 * (m * (Y q.2.1 * Y q.2.2))))
    simp only [Matrix.mul_assoc]
  -- carry `m` to the end
  have h4 : lnorm (lmul (row2 Y m) Y - row3 Y m) ≤ γ := by
    have e1 : lmul (row2 Y m) Y - row3 Y m = -lmul (lmul Y Y) (comm m Y) := by
      funext q
      show Y q.1.1 * Y q.1.2 * m * Y q.2 - Y q.1.1 * Y q.1.2 * Y q.2 * m
        = -(Y q.1.1 * Y q.1.2 * (Y q.2 * m - m * Y q.2))
      noncomm_ring
    rw [e1, lnorm_neg]
    exact (lnorm_lmul_le_right _ (full_two hY).bdd).trans hγ
  have h5 : lnorm ((fun q : (ι × ι) × ι => Y q.1.1 * (m * (Y q.1.2 * Y q.2))) - row3 Y m) ≤ γ + γ := by
    have e1 : lnorm ((fun q : (ι × ι) × ι => Y q.1.1 * (m * (Y q.1.2 * Y q.2))) - row3 Y m)
        = lnorm (lmul Y (comm m (lmul Y Y))) := by
      have e2 : ∀ A : ι × (ι × ι) → Mat d, lsq (fun q : (ι × ι) × ι => A (Equiv.prodAssoc ι ι ι q)) = lsq A := fun A =>
        Equiv.sum_comp (Equiv.prodAssoc ι ι ι) fun q => msq (A q)
      rw [← lnorm_neg, lnorm, lnorm, ← e2 (lmul Y (comm m (lmul Y Y)))]
      refine congrArg Real.sqrt (congrArg lsq (funext fun q => ?_))
      show -(Y q.1.1 * (m * (Y q.1.2 * Y q.2)) - Y q.1.1 * Y q.1.2 * Y q.2 * m)
        = Y q.1.1 * (Y q.1.2 * Y q.2 * m - m * (Y q.1.2 * Y q.2))
      noncomm_ring
    rw [e1]
    exact (lnorm_lmul_le_right _ hY.full.bdd).trans (lnorm_comm_lmul_le hY.full.bdd hY.full.bdd hγ hγ)
  have h6 : lnorm (lmul (row2 Y m) Y) ≤ 1 := (lnorm_lmul_le_left _ hY.full.bdd).trans (lnorm_row2_le hY hm1)
  have h7 : lnorm (fun q : (ι × ι) × ι => Y q.1.1 * (m * (Y q.1.2 * Y q.2))) ≤ 1 := by
    have e2 : lnorm (fun q : (ι × ι) × ι => Y q.1.1 * (m * (Y q.1.2 * Y q.2)))
        = lnorm (lmul Y fun q : ι × ι => m * lmul Y Y q) :=
      congrArg Real.sqrt (Equiv.sum_comp (Equiv.prodAssoc ι ι ι)
        fun q => msq (lmul Y (fun q : ι × ι => m * lmul Y Y q) q))
    rw [e2]
    exact (lnorm_lmul_le_right _ hY.full.bdd).trans ((lnorm_mul_left_le (full_two hY).bdd m).trans hm1)
  have h8 := sel_sub_le (fun q : (ι × ι) × ι => l q.1.1 ≤ l q.1.2 ∧ l q.2 ≤ l q.1.2) h6 (lnorm_row3_le hY hm1) h4
  have h9 := sel_sub_le (fun q : (ι × ι) × ι => l q.1.1 ≤ l q.1.2 ∧ l q.2 ≤ l q.1.2) h7 (lnorm_row3_le hY hm1) h5
  rw [h2, h3] at h1
  linarith

/-- **Rows of three:** the last member is later than both others in at most `7/16` of the cases. -/
theorem last_latest_le : sel (fun q : (ι × ι) × ι => l q.1.1 < l q.2 ∧ l q.1.2 < l q.2) (row3 Y m)
    ≤ 7 / 16 * msq m + 5 * γ + 2 * γ ^ 2 := by
  have h1 := (quarter_le_four hY hm hm1 hγ).trans (four_le hY hm hm1 hγ)
  have h2 := rev_three hY hm hm1 hγ fun a b c => a < c ∧ b < c
  have h3 := sel_add_le (P := fun q : (ι × ι) × ι => l q.1.1 < l q.2 ∧ l q.1.2 < l q.2)
    (Q := fun q => l q.2 < l q.1.1 ∧ l q.1.2 < l q.1.1) (R := fun q => ¬ (l q.1.1 ≤ l q.1.2 ∧ l q.2 ≤ l q.1.2))
    (fun q hq h => absurd hq.2 (not_lt.2 h.2)) (fun q hq h => absurd hq.2 (not_lt.2 h.1))
    (fun q hq h => lt_asymm hq.1 h.1) (row3 Y m)
  have h4 := sel_add_not (fun q : (ι × ι) × ι => l q.1.1 ≤ l q.1.2 ∧ l q.2 ≤ l q.1.2) (row3 Y m)
  rw [lsq_row3 hY] at h4
  linarith

/-- The same, the other way round: the last member is not later than both others in at least `9/16` of the cases. -/
theorem le_not_last_latest : 9 / 16 * msq m - 5 * γ - 2 * γ ^ 2
    ≤ sel (fun q : (ι × ι) × ι => ¬ (l q.1.1 < l q.2 ∧ l q.1.2 < l q.2)) (row3 Y m) := by
  have h1 := last_latest_le hY hm hm1 hγ
  have h2 := sel_add_not (fun q : (ι × ι) × ι => l q.1.1 < l q.2 ∧ l q.1.2 < l q.2) (row3 Y m)
  rw [lsq_row3 hY] at h2
  linarith

end rows

end

end HotelGroupNotHyperlinear.Proof.Crew

end

/-! ## Two parents and one opponent -/

section

set_option autoImplicit false

open Matrix

open scoped Matrix

namespace HotelGroupNotHyperlinear.Proof.Silent

open Labels

open Crew (sel sel_add_not sel_comp sel_congr sel_drop_first Gens row2 row3 full_two lsq_row2 half_le_two le_not_last_latest)

noncomputable section

variable {d M : ℕ} {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]

/-! ### The later generation wins -/

theorem le_up {a b : Fin (M + 1)} (h : a ≤ b) : a ≤ up b := by
  have h1 : (a : ℕ) ≤ (b : ℕ) := h
  have h2 := a.isLt
  show (a : ℕ) ≤ min M ((b : ℕ) + 1)
  omega

theorem win_nonneg {a b : Fin (M + 1)} (h : a ≤ b) : 0 ≤ win a b := by
  unfold win
  by_cases h1 : a < b
  · rw [if_pos h1]
    exact zero_le_one
  · rw [if_neg h1, if_neg (not_lt.2 h)]

/-! ### Rows of three -/

/-- A row of three, with `m` between the first two members. -/
def row (m : Mat d) (U V W : ι → Mat d) (q : (ι × ι) × ι) : Mat d := U q.1.1 * m * V q.1.2 * W q.2

/-- What the product of the first two members gains against the last one. -/
def rowGain (l : ι → Fin (M + 1)) (m : Mat d) (U V W : ι → Mat d) : ℝ :=
  ∑ q : (ι × ι) × ι, win (l q.2) (up (max (l q.1.1) (l q.1.2))) * msq (row m U V W q)

/-- The product wins if one parent is at least as late as the opponent, except against the last generation. -/
theorem le_rowGain (l : ι → Fin (M + 1)) {P : (ι × ι) × ι → Prop} (hP : ∀ q, P q → l q.2 ≤ max (l q.1.1) (l q.1.2))
    (m : Mat d) (U V W : ι → Mat d) :
    sel P (row m U V W) - sel (fun q => ¬ P q) (row m U V W) - sel (fun q => l q.2 = Fin.last M) (row m U V W)
      ≤ rowGain l m U V W := by
  unfold sel rowGain
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun q _ => ?_
  have h0 := msq_nonneg (row m U V W q)
  have h1 := mul_le_mul_of_nonneg_right (abs_le.1 (abs_win_le (l q.2) (up (max (l q.1.1) (l q.1.2))))).1 h0
  by_cases h : P q
  · rw [if_pos h, if_neg (not_not.2 h)]
    have h2 := mul_nonneg (win_nonneg (le_up (hP q h))) h0
    by_cases h3 : l q.2 = Fin.last M
    · rw [if_pos h3]
      linarith
    · have h4 : win (l q.2) (up (max (l q.1.1) (l q.1.2))) = 1 := if_pos (lt_up (hP q h) h3)
      rw [if_neg h3, h4]
      linarith
  · rw [if_neg h, if_pos h]
    by_cases h3 : l q.2 = Fin.last M
    · rw [if_pos h3]
      linarith
    · rw [if_neg h3]
      linarith

/-- The first member of a row and a unitary matrix may be left out. -/
theorem sel_row {U : ι → Mat d} (hU : gramR U = 1) (V W : ι → Mat d) (u : UMat d) (P : ι × ι → Prop) :
    sel (fun q : (ι × ι) × ι => P (q.1.2, q.2)) (row (u : Mat d) U V W) = sel P (lmul V W) := by
  have h1 : sel (fun q : (ι × ι) × ι => P (q.1.2, q.2)) (row (u : Mat d) U V W)
      = sel (fun q : ι × (ι × ι) => P q.2) (fun q => U q.1 * ((u : Mat d) * lmul V W q.2)) := by
    rw [← sel_comp (Equiv.prodAssoc ι ι ι) (fun q : ι × (ι × ι) => P q.2)
      (fun q => U q.1 * ((u : Mat d) * lmul V W q.2))]
    refine sel_congr (fun q => Iff.rfl) fun q => ?_
    show msq (U q.1.1 * (u : Mat d) * V q.1.2 * W q.2) = msq (U q.1.1 * ((u : Mat d) * (V q.1.2 * W q.2)))
    simp only [Matrix.mul_assoc]
  rw [h1, sel_drop_first hU P (fun k => (u : Mat d) * lmul V W k)]
  exact sel_congr (fun _ => Iff.rfl) fun k => msq_unitary_mul u _

theorem sel_true (A : κ → Mat d) : sel (fun _ => True) A = lsq A := by
  unfold sel lsq
  exact Finset.sum_congr rfl fun _ _ => if_pos trivial

theorem lsq_row (hd : 0 < d) {U V W : ι → Mat d} (hU : gramR U = 1) (hV : Full V) (hW : Full W) (u : UMat d) :
    lsq (row (u : Mat d) U V W) = 1 := by
  calc lsq (row (u : Mat d) U V W) = sel (fun _ => True) (row (u : Mat d) U V W) := (sel_true _).symm
    _ = sel (fun _ => True) (lmul V W) := sel_row hU V W u fun _ => True
    _ = lsq (lmul V W) := sel_true _
    _ = 1 := lsq_full hd (hV.lmul hW)

theorem rowGain_le (hd : 0 < d) (l : ι → Fin (M + 1)) {U V W : ι → Mat d} (hU : gramR U = 1) (hV : Full V) (hW : Full W)
    (u : UMat d) : rowGain l (u : Mat d) U V W ≤ 1 := by
  refine le_of_le_of_eq ?_ (lsq_row hd hU hV hW u)
  unfold rowGain lsq
  exact Finset.sum_le_sum fun q _ => mul_le_of_le_one_left (msq_nonneg _) (abs_le.1 (abs_win_le _ _)).2

/-- If `P` has the weight `t`, then the product gains at least `t - (1 - t)`, up to the weight of the last generation. -/
theorem le_rowGain_of_sel (hd : 0 < d) {Y : ι → Mat d} (hY : Full Y) (l : ι → Fin (M + 1)) (u : UMat d)
    {P : (ι × ι) × ι → Prop} (hP : ∀ q, P q → l q.2 ≤ max (l q.1.1) (l q.1.2)) {t : ℝ}
    (ht : t ≤ sel P (row (u : Mat d) Y Y Y)) :
    2 * t - 1 - sel (fun j => l j = Fin.last M) Y ≤ rowGain l (u : Mat d) Y Y Y := by
  have h1 := le_rowGain l hP (u : Mat d) Y Y Y
  have h2 := sel_add_not P (row (u : Mat d) Y Y Y)
  rw [lsq_row hd hY.1 hY hY u] at h2
  have h3 : sel (fun q : (ι × ι) × ι => l q.2 = Fin.last M) (row (u : Mat d) Y Y Y) = sel (fun j => l j = Fin.last M) Y :=
    (sel_row hY.1 Y Y u fun q => l q.2 = Fin.last M).trans (sel_drop_first hY.1 (fun j => l j = Fin.last M) Y)
  rw [h3] at h1
  linarith

section OneList

variable {Y : ι → Mat d} {l : ι → Fin (M + 1)} {e : ι ≃ ι}

/-- The matrix `1` at the end of a row changes nothing. -/
theorem one_spec (hd : 0 < d) (hY : Gens Y l e) :
    msq (1 : Mat d) = 1 ∧ mnorm (1 : Mat d) ≤ 1 ∧ lnorm (Crew.comm (1 : Mat d) Y) ≤ 0 := by
  have e2 : row2 Y 1 = lmul Y Y := funext fun q => Matrix.mul_one _
  have h1 : msq (1 : Mat d) = 1 := by
    have h := lsq_row2 (m := 1) hY
    rw [e2, lsq_full hd (full_two hY)] at h
    exact h.symm
  refine ⟨h1, ?_, ?_⟩
  · rw [mnorm, h1, Real.sqrt_one]
  · have e3 : Crew.comm (1 : Mat d) Y = 0 := funext fun k => by
      show Y k * 1 - 1 * Y k = 0
      rw [Matrix.mul_one, Matrix.one_mul, sub_self]
    rw [e3, lnorm_zero]

/-- **Without the lamp** the product gains at least `1/8`: in a row of three, the last member is later than both others with
probability at most `7/16`. -/
theorem le_rowGain_one (hd : 0 < d) (hY : Gens Y l e) :
    1 / 8 - sel (fun j => l j = Fin.last M) Y ≤ rowGain l ((1 : UMat d) : Mat d) Y Y Y := by
  obtain ⟨h1, h2, h3⟩ := one_spec hd hY
  have h4 := le_not_last_latest hY conjTranspose_one h2 h3
  have h5 : sel (fun q : (ι × ι) × ι => ¬ (l q.1.1 < l q.2 ∧ l q.1.2 < l q.2)) (row3 Y 1)
      = sel (fun q : (ι × ι) × ι => ¬ (l q.1.1 < l q.2 ∧ l q.1.2 < l q.2)) (row ((1 : UMat d) : Mat d) Y Y Y) :=
    sel_congr (fun _ => Iff.rfl) fun q => by
      show msq (Y q.1.1 * Y q.1.2 * Y q.2 * 1) = msq (Y q.1.1 * 1 * Y q.1.2 * Y q.2)
      rw [Matrix.mul_one, Matrix.mul_one]
  rw [h1, h5] at h4
  have h6 := le_rowGain_of_sel hd hY.full l 1 (P := fun q => ¬ (l q.1.1 < l q.2 ∧ l q.1.2 < l q.2)) (t := 9 / 16)
    (fun q hq => by
      rcases not_and_or.1 hq with h | h
      · exact (not_lt.1 h).trans (le_max_left _ _)
      · exact (not_lt.1 h).trans (le_max_right _ _)) (by linarith)
  linarith

/-- **With the lamp** already the second parent makes the game fair. -/
theorem le_rowGain_lamp (hd : 0 < d) (hY : Gens Y l e) (x : UMat d) :
    -sel (fun j => l j = Fin.last M) Y ≤ rowGain l (x : Mat d) Y Y Y := by
  obtain ⟨h1, h2, h3⟩ := one_spec hd hY
  have h4 := half_le_two hY conjTranspose_one h2 h3
  have e2 : row2 Y 1 = lmul Y Y := funext fun q => Matrix.mul_one _
  rw [h1, e2] at h4
  have h5 : sel (fun q : (ι × ι) × ι => l q.2 ≤ l q.1.2) (row (x : Mat d) Y Y Y)
      = sel (fun q : ι × ι => l q.2 ≤ l q.1) (lmul Y Y) := sel_row hY.full.1 Y Y x fun q => l q.2 ≤ l q.1
  have h6 := le_rowGain_of_sel hd hY.full l x (P := fun q => l q.2 ≤ l q.1.2) (t := 1 / 2)
    (fun q hq => hq.trans (le_max_right _ _)) (by
      rw [h5]
      linarith)
  linarith

end OneList

/-! ### The litter -/

/-- **The four sorts of products:** both orders, without and with the lamp. -/
theorem gain_litter (l : ι → Fin (M + 1)) (x : UMat d) (A B W : ι → Mat d) :
    gain l W (litterGen l) (litter x A B) = 1 / 4 * (rowGain l ((1 : UMat d) : Mat d) A B W
      + rowGain l ((1 : UMat d) : Mat d) B A W + rowGain l (x : Mat d) A B W + rowGain l (x : Mat d) B A W) := by
  have key : ∀ (m : Mat d) (U V : ι → Mat d) (H : ι × ι → Mat d), (∀ p, H p = (1 / 2 : ℝ) • (U p.1 * m * V p.2)) →
      ∑ p : ι × ι, ∑ i, win (l i) (up (max (l p.1) (l p.2))) * msq (H p * W i) = 1 / 4 * rowGain l m U V W := by
    intro m U V H hH
    have e : rowGain l m U V W = ∑ p : ι × ι, ∑ i, win (l i) (up (max (l p.1) (l p.2)))
        * msq (U p.1 * m * V p.2 * W i) := Fintype.sum_prod_type _
    rw [e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hH, Matrix.smul_mul, msq_real_smul]
    ring
  have k1 : ∑ p : ι × ι, ∑ i, win (l i) (litterGen l (false, false, p)) * msq (litter x A B (false, false, p) * W i)
      = 1 / 4 * rowGain l ((1 : UMat d) : Mat d) A B W :=
    key _ A B (fun p => litter x A B (false, false, p)) fun p => by
      show (1 / 2 : ℝ) • (A p.1 * B p.2) = (1 / 2 : ℝ) • (A p.1 * 1 * B p.2)
      rw [Matrix.mul_one]
  have k2 : ∑ p : ι × ι, ∑ i, win (l i) (litterGen l (false, true, p)) * msq (litter x A B (false, true, p) * W i)
      = 1 / 4 * rowGain l ((1 : UMat d) : Mat d) B A W :=
    key _ B A (fun p => litter x A B (false, true, p)) fun p => by
      show (1 / 2 : ℝ) • (B p.1 * A p.2) = (1 / 2 : ℝ) • (B p.1 * 1 * A p.2)
      rw [Matrix.mul_one]
  have k3 : ∑ p : ι × ι, ∑ i, win (l i) (litterGen l (true, false, p)) * msq (litter x A B (true, false, p) * W i)
      = 1 / 4 * rowGain l (x : Mat d) A B W := key _ A B (fun p => litter x A B (true, false, p)) fun _ => rfl
  have k4 : ∑ p : ι × ι, ∑ i, win (l i) (litterGen l (true, true, p)) * msq (litter x A B (true, true, p) * W i)
      = 1 / 4 * rowGain l (x : Mat d) B A W := key _ B A (fun p => litter x A B (true, true, p)) fun _ => rfl
  have h1 : gain l W (litterGen l) (litter x A B) = ∑ θ : Bool, ∑ o : Bool, ∑ p : ι × ι, ∑ i,
      win (l i) (litterGen l (θ, o, p)) * msq (litter x A B (θ, o, p) * W i) := by
    rw [gain, Finset.sum_comm, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun θ _ => Fintype.sum_prod_type _
  rw [h1]
  simp only [Fintype.sum_bool]
  rw [k1, k2, k3, k4]
  ring

theorem gain_litter_le (hd : 0 < d) (l : ι → Fin (M + 1)) (x : UMat d) {A B W : ι → Mat d} (hA : Full A) (hB : Full B)
    (hW : Full W) : gain l W (litterGen l) (litter x A B) ≤ 1 := by
  rw [gain_litter]
  have h1 := rowGain_le hd l hA.1 hB hW 1
  have h2 := rowGain_le hd l hB.1 hA hW 1
  have h3 := rowGain_le hd l hA.1 hB hW x
  have h4 := rowGain_le hd l hB.1 hA hW x
  linarith

/-! ### Rooms by lot -/

/-- Three members of the mixture are three rooms and three members of the lists. -/
def sortRooms (τ ι : Type*) : ((τ × ι) × (τ × ι)) × (τ × ι) ≃ τ × (τ × (τ × ((ι × ι) × ι))) where
  toFun q := (q.2.1, (q.1.1.1, (q.1.2.1, ((q.1.1.2, q.1.2.2), q.2.2))))
  invFun z := (((z.2.1, z.2.2.2.1.1), (z.2.2.1, z.2.2.2.1.2)), (z.1, z.2.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_mul_sq [Nonempty τ] : (Fintype.card τ : ℝ) * (√(Fintype.card τ : ℝ))⁻¹ ^ 2 = 1 := by
  rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

/-- The sum over all rooms is the gain in the mixture of all lists. -/
theorem sum_rowGain [Nonempty τ] (l : ι → Fin (M + 1)) (m : Mat d) (X : τ → ι → Mat d) :
    ∑ i, ∑ k, ∑ k', rowGain l m (X k) (X k') (X i)
      = (Fintype.card τ : ℝ) ^ 3 * rowGain (fun p : τ × ι => l p.2) m (lavg X) (lavg X) (lavg X) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (√(Fintype.card τ : ℝ))⁻¹ := ⟨_, rfl⟩
  have h1 : (Fintype.card τ : ℝ) * c ^ 2 = 1 := by
    rw [hc]
    exact card_mul_sq
  have h2 : ∀ p, lavg X p = c • X p.1 p.2 := fun p => by
    rw [hc]
    rfl
  have h3 : ∀ q : ((τ × ι) × (τ × ι)) × (τ × ι), (Fintype.card τ : ℝ) ^ 3 * msq (row m (lavg X) (lavg X) (lavg X) q)
      = msq (row m (X q.1.1.1) (X q.1.2.1) (X q.2.1) ((q.1.1.2, q.1.2.2), q.2.2)) := fun q => by
    obtain ⟨R, hR⟩ : ∃ R, R = row m (X q.1.1.1) (X q.1.2.1) (X q.2.1) ((q.1.1.2, q.1.2.2), q.2.2) := ⟨_, rfl⟩
    have e : row m (lavg X) (lavg X) (lavg X) q = c • c • c • R := by
      rw [hR]
      show lavg X q.1.1 * m * lavg X q.1.2 * lavg X q.2
        = c • c • c • (X q.1.1.1 q.1.1.2 * m * X q.1.2.1 q.1.2.2 * X q.2.1 q.2.2)
      rw [h2, h2, h2]
      simp only [Matrix.smul_mul, Matrix.mul_smul]
    rw [e, ← hR, msq_real_smul, msq_real_smul, msq_real_smul]
    linear_combination (msq R * (1 + Fintype.card τ * c ^ 2 + (Fintype.card τ * c ^ 2) ^ 2)) * h1
  calc ∑ i, ∑ k, ∑ k', rowGain l m (X k) (X k') (X i)
      = ∑ z : τ × (τ × (τ × ((ι × ι) × ι))), win (l z.2.2.2.2) (up (max (l z.2.2.2.1.1) (l z.2.2.2.1.2)))
          * msq (row m (X z.2.1) (X z.2.2.1) (X z.1) z.2.2.2) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun k _ => Eq.symm (Fintype.sum_prod_type _)
    _ = ∑ q : ((τ × ι) × (τ × ι)) × (τ × ι), win (l q.2.2) (up (max (l q.1.1.2) (l q.1.2.2)))
          * msq (row m (X q.1.1.1) (X q.1.2.1) (X q.2.1) ((q.1.1.2, q.1.2.2), q.2.2)) :=
        (Equiv.sum_comp (sortRooms τ ι) fun z => win (l z.2.2.2.2) (up (max (l z.2.2.2.1.1) (l z.2.2.2.1.2)))
          * msq (row m (X z.2.1) (X z.2.2.1) (X z.1) z.2.2.2)).symm
    _ = (Fintype.card τ : ℝ) ^ 3 * rowGain (fun p : τ × ι => l p.2) m (lavg X) (lavg X) (lavg X) := by
        rw [rowGain, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => Eq.trans ?_ (mul_left_comm _ _ _)
        exact congrArg (fun y => win (l q.2.2) (up (max (l q.1.1.2) (l q.1.2.2))) * y) (h3 q).symm

theorem sel_of_msq {A B : κ → Mat d} {c : ℝ} (h : ∀ k, msq (A k) = c * msq (B k)) (P : κ → Prop) :
    sel P A = c * sel P B := by
  unfold sel
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hP : P k
  · rw [if_pos hP, if_pos hP, h k]
  · rw [if_neg hP, if_neg hP, mul_zero]

section Rooms

variable [Nonempty τ] {X : ι → Mat d} {l : ι → Fin (M + 1)} {e : ι ≃ ι}

/-- In the mixture of all copies, each part has the same weight as in the list itself. -/
theorem sel_lavg (r : τ → UMat d) (X : ι → Mat d) (P : ι → Prop) :
    sel (fun p : τ × ι => P p.2) (lavg fun i => lconj (r i) X) = sel P X := by
  have h1 : ∀ i j, msq (lavg (fun i => lconj (r i) X) (i, j)) = (√(Fintype.card τ : ℝ))⁻¹ ^ 2 * msq (X j) := fun i j => by
    show msq ((√(Fintype.card τ : ℝ))⁻¹ • ((r i : Mat d) * X j * (r i : Mat d)ᴴ)) = _
    rw [msq_real_smul, msq_conj]
  calc sel (fun p : τ × ι => P p.2) (lavg fun i => lconj (r i) X)
      = ∑ i : τ, sel P (fun j => lavg (fun i => lconj (r i) X) (i, j)) := Fintype.sum_prod_type _
    _ = ∑ _i : τ, (√(Fintype.card τ : ℝ))⁻¹ ^ 2 * sel P X := Finset.sum_congr rfl fun i _ => sel_of_msq (h1 i) P
    _ = sel P X := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, card_mul_sq, one_mul]

theorem gens_lavg (hX : Full X) (he : ∀ i, X (e i) = (X i)ᴴ) (hl : ∀ i, l (e i) = l i) (r : τ → UMat d) :
    Gens (lavg fun i => lconj (r i) X) (fun p : τ × ι => l p.2) (Equiv.prodCongrRight fun _ => e) where
  full := Full.lavg fun i => hX.lconj (r i)
  star p := by
    show (√(Fintype.card τ : ℝ))⁻¹ • ((r p.1 : Mat d) * X (e p.2) * (r p.1 : Mat d)ᴴ)
      = ((√(Fintype.card τ : ℝ))⁻¹ • ((r p.1 : Mat d) * X p.2 * (r p.1 : Mat d)ᴴ))ᴴ
    rw [he, conjTranspose_smul, star_trivial, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  lab p := hl p.2

/-- **On average over all rooms** the products gain at least `1/16`, up to the weight of the last generation. -/
theorem le_sum_gain (hd : 0 < d) (hX : Full X) (he : ∀ i, X (e i) = (X i)ᴴ) (hl : ∀ i, l (e i) = l i) (r : τ → UMat d)
    (x : UMat d) : (Fintype.card τ : ℝ) ^ 3 * (1 / 16 - sel (fun j => l j = Fin.last M) X)
      ≤ ∑ i, ∑ k, ∑ k', gain l (lconj (r i) X) (litterGen l) (litter x (lconj (r k) X) (lconj (r k') X)) := by
  have hY := gens_lavg hX he hl r
  have h1 := le_rowGain_one hd hY
  have h2 := le_rowGain_lamp hd hY x
  have h0 : sel (fun p : τ × ι => l p.2 = Fin.last M) (lavg fun i => lconj (r i) X) = sel (fun j => l j = Fin.last M) X :=
    sel_lavg r X fun j => l j = Fin.last M
  rw [h0] at h1 h2
  have h3 : ∀ m : Mat d, ∑ i, ∑ k, ∑ k', rowGain l m (lconj (r k') X) (lconj (r k) X) (lconj (r i) X)
      = ∑ i, ∑ k, ∑ k', rowGain l m (lconj (r k) X) (lconj (r k') X) (lconj (r i) X) := fun m =>
    Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have h4 : ∀ m : Mat d, ∑ i, ∑ k, ∑ k', rowGain l m (lconj (r k) X) (lconj (r k') X) (lconj (r i) X)
      = (Fintype.card τ : ℝ) ^ 3 * rowGain (fun p : τ × ι => l p.2) m (lavg fun i => lconj (r i) X)
        (lavg fun i => lconj (r i) X) (lavg fun i => lconj (r i) X) := fun m => sum_rowGain l m fun i => lconj (r i) X
  simp only [gain_litter, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [h3, h3, h4, h4]
  have h5 : (0 : ℝ) ≤ (Fintype.card τ : ℝ) ^ 3 := by positivity
  have h6 := mul_le_mul_of_nonneg_left h1 h5
  have h7 := mul_le_mul_of_nonneg_left h2 h5
  linarith

end Rooms

/-- **Two are better than one.**  There are rooms `k` and `k'` for the parents, both different from the room `i` of the opponent,
such that the products gain at least `1/16 - 2/n`, up to the weight of the last generation. -/
theorem exists_good_rooms {n : ℕ} (hd : 0 < d) (hn : 0 < n) {X : ι → Mat d} {l : ι → Fin (M + 1)} {e : ι ≃ ι} (hX : Full X)
    (he : ∀ i, X (e i) = (X i)ᴴ) (hl : ∀ i, l (e i) = l i) (r : Fin n → UMat d) (x : UMat d)
    (hw : 0 ≤ 1 / 16 - 2 / n - ∑ j, (if l j = Fin.last M then msq (X j) else 0)) :
    ∃ i k k' : Fin n, k ≠ i ∧ k' ≠ i ∧ 1 / 16 - 2 / n - ∑ j, (if l j = Fin.last M then msq (X j) else 0)
      ≤ gain l (lconj (r i) X) (litterGen l) (litter x (lconj (r k) X) (lconj (r k') X)) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨W, hW⟩ : ∃ W : Fin n → Fin n → Fin n → ℝ, ∀ i k k', W i k k'
      = gain l (lconj (r i) X) (litterGen l) (litter x (lconj (r k) X) (lconj (r k') X)) := ⟨_, fun _ _ _ => rfl⟩
  have hlate : sel (fun j => l j = Fin.last M) X = ∑ j, (if l j = Fin.last M then msq (X j) else 0) := by
    unfold sel
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : l j = Fin.last M
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  have h1 := le_sum_gain hd hX he hl r x
  rw [hlate, Fintype.card_fin] at h1
  obtain ⟨b, hb⟩ : ∃ b, b = ∑ j, (if l j = Fin.last M then msq (X j) else 0) := ⟨_, rfl⟩
  rw [← hb] at h1 hw
  rw [← hb]
  obtain ⟨w, hw'⟩ : ∃ w : ℝ, w = 1 / 16 - 2 / n - b := ⟨_, rfl⟩
  rw [← hw'] at hw
  rw [← hw']
  simp only [← hW] at h1 ⊢
  by_contra hcon
  have h2 : ∀ i k k', k ≠ i → k' ≠ i → W i k k' < w := fun i k k' h h' => not_le.1 fun h3 => hcon ⟨i, k, k', h, h', h3⟩
  have h3 : ∀ i k k', W i k k' ≤ 1 := fun i k k' => by
    rw [hW]
    exact gain_litter_le hd l x (hX.lconj _) (hX.lconj _) (hX.lconj _)
  have h4 : ∀ i k k', W i k k' ≤ w + (if k = i then (1 : ℝ) else 0) + (if k' = i then (1 : ℝ) else 0) := fun i k k' => by
    have h5 := h3 i k k'
    by_cases h : k = i
    · have h6 : (0 : ℝ) ≤ if k' = i then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      rw [if_pos h]
      linarith
    · rw [if_neg h]
      by_cases h' : k' = i
      · rw [if_pos h']
        linarith
      · rw [if_neg h']
        linarith [h2 i k k' h h']
  -- If all three rooms are the same, the bound is not reached.
  have h5 : ∑ i, ∑ k, ∑ k', W i k k'
      < ∑ i : Fin n, ∑ k : Fin n, ∑ k' : Fin n, (w + (if k = i then (1 : ℝ) else 0) + (if k' = i then (1 : ℝ) else 0)) := by
    obtain ⟨i₀⟩ : Nonempty (Fin n) := inferInstance
    have h6 : W i₀ i₀ i₀ < w + (if i₀ = i₀ then (1 : ℝ) else 0) + (if i₀ = i₀ then (1 : ℝ) else 0) := by
      rw [if_pos (Eq.refl i₀)]
      linarith [h3 i₀ i₀ i₀]
    exact Finset.sum_lt_sum
      (fun i _ => Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun k' _ => h4 i k k')
      ⟨i₀, Finset.mem_univ _, Finset.sum_lt_sum (fun k _ => Finset.sum_le_sum fun k' _ => h4 i₀ k k')
        ⟨i₀, Finset.mem_univ _, Finset.sum_lt_sum (fun k' _ => h4 i₀ i₀ k') ⟨i₀, Finset.mem_univ _, h6⟩⟩⟩
  have h6 : ∀ (i : Fin n) (c : ℝ), ∑ k : Fin n, (c + if k = i then (1 : ℝ) else 0) = n * c + 1 := fun i c => by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq',
      if_pos (Finset.mem_univ i)]
  have h7 : ∑ i : Fin n, ∑ k : Fin n, ∑ k' : Fin n, (w + (if k = i then (1 : ℝ) else 0) + (if k' = i then (1 : ℝ) else 0))
      = (n : ℝ) ^ 3 * w + 2 * (n : ℝ) ^ 2 := by
    have h8 : ∀ i : Fin n, ∑ k : Fin n, ∑ k' : Fin n,
        (w + (if k = i then (1 : ℝ) else 0) + (if k' = i then (1 : ℝ) else 0)) = n * (n * w + 1) + n := fun i => by
      calc _ = ∑ k : Fin n, ((n : ℝ) * (w + if k = i then (1 : ℝ) else 0) + 1) := Finset.sum_congr rfl fun k _ => h6 i _
        _ = n * (n * w + 1) + n := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, h6 i w, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one]
    calc _ = ∑ _i : Fin n, ((n : ℝ) * (n * w + 1) + n) := Finset.sum_congr rfl fun i _ => h8 i
      _ = (n : ℝ) ^ 3 * w + 2 * (n : ℝ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have h8 : (n : ℝ) ^ 3 * (2 / n) = 2 * (n : ℝ) ^ 2 := by
    calc (n : ℝ) ^ 3 * (2 / n) = 2 * (n : ℝ) ^ 2 * (n / n) := by ring
      _ = 2 * (n : ℝ) ^ 2 := by rw [div_self hn', mul_one]
  have h9 : (n : ℝ) ^ 3 * w + 2 * (n : ℝ) ^ 2 = (n : ℝ) ^ 3 * (1 / 16 - b) := by
    rw [hw', ← h8]
    ring
  linarith

end

end HotelGroupNotHyperlinear.Proof.Silent

end
