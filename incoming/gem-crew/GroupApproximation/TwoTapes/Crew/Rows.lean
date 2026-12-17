import GroupApproximation.TwoTapes.Labels.BestOfSix
import GroupApproximation.TwoTapes.Labels.View

/-!
# Rows of three

Every member of a full symmetric list `Y` belongs to a generation, and `u*` belongs to the same generation as `u`.  Let `m`
be a matrix with `m = m*` and `|m| ≤ 1` that nearly commutes with the list: `|Y m - m Y| ≤ γ`.  Give a row `b₁, b₂, b₃` of
members of `Y` the weight `|b₁ b₂ b₃ m|²`.  All rows together weigh `|m|²`.

* `last_latest_le`: the rows in which `b₃` is later than both `b₁` and `b₂` weigh at most `7/16 |m|² + 5 γ + 2 γ²`;
* `half_le_first`: those in which `b₁` is at least as late as `b₃` weigh at least `1/2 |m|² - 3 γ`;
* `half_le_middle`: those in which `b₂` is at least as late as `b₃` weigh at least `1/2 |m|² - 2 γ`.

A row may be read backwards, and its first or its last member may be left out.  For the first estimate take rows of four,
`b₁, b₂, b₃, b₄`, with `b₂ ≥ b₁` and `b₃ ≥ b₄`.  By the inequality of Cauchy and Schwarz they weigh at least `1/4 |m|²`
(`quarter_le_four`).  The later one of `b₂, b₃` is at least as late as both its neighbours.

`sel P A` is the weight of the members of the list `A` that have the property `P`.
-/

open Matrix
open scoped ComplexOrder

namespace GroupApproximation.TwoTapes.Crew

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

theorem gramL_posSemidef (Z : κ → Mat d) : (gramL Z).PosSemidef := by
  rw [← gramR_ladj]
  exact gramR_posSemidef _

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

/-- **Rows of three:** the first member is at least as late as the last one half of the time. -/
theorem half_le_first : 1 / 2 * msq m - 3 * γ ≤ sel (fun q : (ι × ι) × ι => l q.2 ≤ l q.1.1) (row3 Y m) := by
  have h1 := sel_add_not (fun q : (ι × ι) × ι => l q.2 ≤ l q.1.1) (row3 Y m)
  rw [lsq_row3 hY] at h1
  have h2 := rev_three hY hm hm1 hγ fun a _ c => ¬ c ≤ a
  have h3 := sel_mono (P := fun q : (ι × ι) × ι => ¬ l q.1.1 ≤ l q.2) (Q := fun q => l q.2 ≤ l q.1.1)
    (fun q hq => (not_le.1 hq).le) (row3 Y m)
  linarith

/-- **Rows of three:** the middle member is at least as late as the last one half of the time. -/
theorem half_le_middle : 1 / 2 * msq m - 2 * γ ≤ sel (fun q : (ι × ι) × ι => l q.2 ≤ l q.1.2) (row3 Y m) := by
  have h1 : sel (fun q : (ι × ι) × ι => l q.2 ≤ l q.1.2) (row3 Y m)
      = sel (fun q : ι × (ι × ι) => l q.2.2 ≤ l q.2.1) (fun q => Y q.1 * row2 Y m q.2) := by
    rw [← sel_comp (Equiv.prodAssoc ι ι ι) (fun q : ι × (ι × ι) => l q.2.2 ≤ l q.2.1)
      (fun q => Y q.1 * row2 Y m q.2)]
    refine sel_congr (fun q => Iff.rfl) fun q => ?_
    show msq (Y q.1.1 * Y q.1.2 * Y q.2 * m) = msq (Y q.1.1 * (Y q.1.2 * Y q.2 * m))
    simp only [Matrix.mul_assoc]
  rw [h1, sel_drop_first hY.full.1 (fun q : ι × ι => l q.2 ≤ l q.1) (row2 Y m)]
  exact half_le_two hY hm hm1 hγ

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

end GroupApproximation.TwoTapes.Crew
