import GroupApproximation.TwoTapes.Hotel.Notice

/-!
# Hidden switches are noticed, for a check that multiplies its switch by a scalar

In `Hotel/Notice.lean` a check anticommutes with its switch, and the checks are Hermitian.  Here the checks `w e` are any
unitary matrices, and `w e * x e * (w e)⁻¹` is close to `ω • x e`, where `|ω| = 1` and `ω ≠ 1`.

* `IsHalf P`: `P = (1 + W) / 2` for a unitary `W`.  Such a matrix is not a projection, but by the parallelogram identity
  `|M P| ^ 2 + |M (1 - P)| ^ 2 = |M| ^ 2` (`IsHalf.split`), and this is all we need;
* `sum_ask`, `ask_mul`, `ask_near`: the lemmas about the questions `ask` for such matrices;
* `phaseCut`: the list `H'` of the text, in which the switches are told apart without errors;
* `notice_phase`: the proposition, `m_Y(YYYQYYY) ≥ 5/8 - κ - 7 δ` with `κ = 12 / (N |1 - ω| ^ 2)` and
  `δ = 7 N ε / |1 - ω| ≤ 1`, when `Q` is the mixture of the switches `x e`.

The text has the adjoints of the matrices `P` in the definition of `H'`; the proof works for both.
-/

namespace GroupApproximation.TwoTapes.Perfect

open Hotel Matrix
open scoped ComplexOrder

set_option linter.unusedSectionVars false

noncomputable section

/-! ### Halves -/

section general

variable {k m κ : Type*} [Fintype k] [Fintype m] [Fintype κ]

theorem len_smul (c : ℂ) (A : Matrix k m ℂ) : len (c • A) = ‖c‖ * len A := by
  rw [len, fsq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), len]

theorem len_nonneg (A : Matrix k m ℂ) : 0 ≤ len A := Real.sqrt_nonneg _

variable [DecidableEq m]

/-- `P = (1 + W) / 2` for a unitary `W`. -/
def IsHalf (P : Matrix m m ℂ) : Prop :=
  ∃ W : Matrix m m ℂ, Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧ P = ((1 / 2 : ℝ) : ℂ) • (1 + W)

theorem one_sub_half (W : Matrix m m ℂ) :
    1 - ((1 / 2 : ℝ) : ℂ) • (1 + W) = ((1 / 2 : ℝ) : ℂ) • (1 - W) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  push_cast
  ring

/-- The parallelogram identity. -/
theorem IsHalf.split {P : Matrix m m ℂ} (hP : IsHalf P) (M : Matrix k m ℂ) :
    fsq (M * P) + fsq (M * (1 - P)) = fsq M := by
  obtain ⟨W, -, h2, rfl⟩ := hP
  rw [one_sub_half, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, fsq_smul,
    fsq_smul, fsq_add, fsq_sub, fsq_mul_coiso h2, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

theorem IsHalf.split_left {P : Matrix m m ℂ} (hP : IsHalf P) (X : Matrix m κ ℂ) :
    fsq (P * X) + fsq ((1 - P) * X) = fsq X := by
  obtain ⟨W, h1, -, rfl⟩ := hP
  rw [one_sub_half, Matrix.smul_mul, Matrix.smul_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, fsq_smul,
    fsq_smul, fsq_add, fsq_sub, fsq_iso_mul h1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

theorem IsHalf.mul_le {P : Matrix m m ℂ} (hP : IsHalf P) (X : Matrix m κ ℂ) : fsq (P * X) ≤ fsq X := by
  linarith [hP.split_left X, fsq_nonneg ((1 - P) * X)]

theorem IsHalf.compl_mul_le {P : Matrix m m ℂ} (hP : IsHalf P) (X : Matrix m κ ℂ) :
    fsq ((1 - P) * X) ≤ fsq X := by
  linarith [hP.split_left X, fsq_nonneg (P * X)]

/-! ### The questions -/

/-- At most one question is the first that is answered by "minus". -/
theorem sum_ask : ∀ (n : ℕ) (P : Fin n → Matrix m m ℂ), (∀ i, IsHalf (P i)) → ∀ M : Matrix k m ℂ,
    ∑ i, fsq (M * ask n P i) ≤ fsq M
  | 0, _, _, M => by
    rw [Fin.sum_univ_zero]
    exact fsq_nonneg M
  | n + 1, P, hP, M => by
    rw [Fin.sum_univ_succ, ask_zero]
    have h1 := sum_ask n (fun j => P j.succ) (fun j => hP j.succ) (M * P 0)
    have h2 : ∀ i : Fin n, M * ask (n + 1) P i.succ = M * P 0 * ask n (fun j => P j.succ) i := fun i => by
      rw [ask_succ, Matrix.mul_assoc]
    simp only [h2]
    linarith [(hP 0).split M]

/-- If the questions before `b` are nearly answered by "plus", and the question `b` multiplies by `ν`, then `ask` nearly
multiplies by `ν`.  The errors add up. -/
theorem ask_near {r : ℝ} {ν : ℂ} (hν : ‖ν‖ ≤ 1) (C : Matrix m κ ℂ) : ∀ (n : ℕ) (P : Fin n → Matrix m m ℂ),
    (∀ i, IsHalf (P i)) → ∀ b : Fin n, (∀ α, α < b → len (P α * C - C) ≤ r) →
      len ((1 - P b) * C - ν • C) ≤ r → len (ask n P b * C - ν • C) ≤ ((b : ℕ) + 1) * r
  | 0, _, _, b => b.elim0
  | n + 1, P, hP, b =>
    Fin.cases (motive := fun b : Fin (n + 1) => (∀ α, α < b → len (P α * C - C) ≤ r) →
        len ((1 - P b) * C - ν • C) ≤ r → len (ask (n + 1) P b * C - ν • C) ≤ ((b : ℕ) + 1) * r)
      (fun _ h2 => by
        have h0 : (((0 : Fin (n + 1)) : ℕ) : ℝ) = 0 := by simp
        rw [ask_zero, h0, zero_add, one_mul]
        exact h2)
      (fun i h1 h2 => by
        have h3 := ask_near hν C n (fun j => P j.succ) (fun j => hP j.succ) i
          (fun α hα => h1 α.succ (Fin.succ_lt_succ_iff.2 hα)) h2
        have h4 := h1 0 (Fin.succ_pos i)
        have e : ask (n + 1) P i.succ * C - ν • C
            = P 0 * (ask n (fun j => P j.succ) i * C - ν • C) + ν • (P 0 * C - C) := by
          rw [ask_succ, Matrix.mul_sub, Matrix.mul_smul, smul_sub, Matrix.mul_assoc]
          abel
        have h5 : len (P 0 * (ask n (fun j => P j.succ) i * C - ν • C))
            ≤ len (ask n (fun j => P j.succ) i * C - ν • C) := Real.sqrt_le_sqrt ((hP 0).mul_le _)
        have h6 : ((i.succ : ℕ) : ℝ) = (i : ℕ) + 1 := by rw [Fin.val_succ, Nat.cast_add, Nat.cast_one]
        have h7 : len (ν • (P 0 * C - C)) ≤ r := by
          rw [len_smul]
          exact (mul_le_of_le_one_left (len_nonneg _) hν).trans h4
        rw [e, h6]
        refine (len_add_le _ _).trans ?_
        linarith) b

end general

variable {d : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] {v : ι → Mat d} {a : ι → ℝ} {N : ℕ}

/-! ### Conjugation by a check -/

theorem cj_coiso (w : UMat d) : cj w * (cj w)ᴴ = 1 := by
  have h1 : Rm (w : Mat d)ᴴ * (Rm (w : Mat d)ᴴ)ᴴ = 1 := by
    rw [Rm_conj, conjTranspose_conjTranspose, ← Rm_mul, coe_mul_conjTranspose, Rm_one]
  have h2 : Lm (w : Mat d) * (Lm (w : Mat d))ᴴ = 1 := by
    rw [Lm_conj, ← Lm_mul, coe_mul_conjTranspose, Lm_one]
  calc cj w * (cj w)ᴴ = Rm (w : Mat d)ᴴ * (Lm (w : Mat d) * (Lm (w : Mat d))ᴴ) * (Rm (w : Mat d)ᴴ)ᴴ := by
        rw [cj, conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h2, Matrix.mul_one, h1]

theorem isHalf_keep (w : UMat d) : IsHalf (keep w) := ⟨cj w, cj_iso w, cj_coiso w, rfl⟩

theorem keep_phase (w : UMat d) (ω : ℂ) (X : κ → Mat d) :
    (1 - keep w) * colMat X - ((1 - ω) / 2) • colMat X = ((1 / 2 : ℝ) : ℂ) • colMat (ω • X - lconj w X) := by
  have e : colMat (ω • X - lconj w X) = ω • colMat X - colMat (lconj w X) := rfl
  rw [keep, one_sub_half, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, cj_col, e]
  ext p i
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

theorem around1_smul (ω : ℂ) (x : Mat d) (Y : ι → Mat d) : around1 (ω • x) Y = ω • around1 x Y := by
  funext q
  show cube Y q.1 * (ω • x) * cube Y q.2 = ω • (cube Y q.1 * x * cube Y q.2)
  rw [Matrix.mul_smul, Matrix.smul_mul]

theorem mnorm_neg_sub (x y : Mat d) : mnorm (x - y) = mnorm (y - x) := mnorm_sub_rev x y

/-! ### The list with the errors removed -/

/-- The list `H'` of the text: the member `y x_β p` of `YYYQYYY` is replaced by
`ν⁻¹ P_1 ⋯ P_{β-1} (1 - P_β) (y x_β p)`. -/
def phaseCut (ν : ℂ) (v : ι → Mat d) (x w : Fin N → UMat d) :
    Fin N × (((ι × ι) × ι) × ((ι × ι) × ι)) → Mat d :=
  lavg fun e => app (ν⁻¹ • ask N (fun α => keep (w α)) e) (around1 (x e : Mat d) v)

theorem norm_half (ω : ℂ) : ‖(1 - ω) / 2‖ = ‖1 - ω‖ / 2 := by
  rw [norm_div]
  norm_num

/-- The new list is close to `H`. -/
theorem hidden_sub_phaseCut_le (hv : Full v) {x w : Fin N → UMat d} {ε : ℝ} {ω : ℂ} (hω : ‖ω‖ = 1) (hω1 : ω ≠ 1)
    (hε : 0 ≤ ε) (hw : ∀ e, lnorm (lconj (w e) v - v) ≤ ε)
    (hself : ∀ e, mnorm (((w e * x e * (w e)⁻¹ : UMat d) : Mat d) - ω • (x e : Mat d)) ≤ ε)
    (hother : ∀ e f, f ≠ e → mnorm (((w e * x f * (w e)⁻¹ : UMat d) : Mat d) - (x f : Mat d)) ≤ ε) :
    lnorm (hidden x v - phaseCut ((1 - ω) / 2) v x w) ≤ 7 * N * ε / ‖1 - ω‖ := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hd : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  have ht : 0 < ‖1 - ω‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hω1))
  have hr : 0 ≤ 7 * N * ε / ‖1 - ω‖ := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hN) hε) ht.le
  obtain ⟨ν, hν⟩ : ∃ ν, ν = (1 - ω) / 2 := ⟨_, rfl⟩
  have hνn : ‖ν‖ = ‖1 - ω‖ / 2 := by rw [hν, norm_half]
  have hν0 : ν ≠ 0 := norm_pos_iff.1 (by rw [hνn]; linarith)
  have hν1 : ‖ν‖ ≤ 1 := by
    have h1 := norm_sub_le (1 : ℂ) ω
    rw [norm_one, hω] at h1
    rw [hνn]
    linarith
  rw [← hν, Hotel.hidden, phaseCut]
  refine lnorm_lavg_sub_le hr fun e => ?_
  rw [lnorm_sub_rev]
  obtain ⟨L, hL⟩ : ∃ L, L = around1 (x e : Mat d) v := ⟨_, rfl⟩
  rw [← hL]
  -- the checks before `e` hardly move the list
  have h1 : ∀ α, α < e → len (keep (w α) * colMat L - colMat L) ≤ √(d : ℝ) * (7 / 2 * ε) := fun α hα => by
    have h2 : lnorm (lconj (w α) L - L) ≤ 7 * ε := by
      rw [hL, lconj_around1]
      have h3 := around1_close ((w α * x e * (w α)⁻¹ : UMat d) : Mat d) (x e) (hv.lconj (w α)).bdd hv.bdd
      linarith [hw α, hother α e hα.ne']
    rw [keep_sub, len_half, len_col]
    linarith [mul_le_mul_of_nonneg_left h2 hd]
  -- the check `e` nearly multiplies it by `ω`
  have h5 : len ((1 - keep (w e)) * colMat L - ν • colMat L) ≤ √(d : ℝ) * (7 / 2 * ε) := by
    have h2 : lnorm (ω • L - lconj (w e) L) ≤ 7 * ε := by
      rw [hL, lconj_around1, ← around1_smul]
      have h3 := around1_close (ω • (x e : Mat d)) (w e * x e * (w e)⁻¹) hv.bdd (hv.lconj (w e)).bdd
      rw [mnorm_sub_rev, lnorm_sub_rev v] at h3
      linarith [hw e, hself e]
    rw [hν, keep_phase, len_half, len_col]
    linarith [mul_le_mul_of_nonneg_left h2 hd]
  -- the errors add up
  have h6 := ask_near hν1 (colMat L) N (fun α => keep (w α)) (fun α => isHalf_keep (w α)) e h1 h5
  refine lnorm_le_of_len hr ?_
  have e3 : colMat (app (ν⁻¹ • ask N (fun α => keep (w α)) e) L - L)
      = ν⁻¹ • (ask N (fun α => keep (w α)) e * colMat L - ν • colMat L) := by
    have e4 : colMat (app (ν⁻¹ • ask N (fun α => keep (w α)) e) L - L)
        = (ν⁻¹ • ask N (fun α => keep (w α)) e) * colMat L - colMat L := rfl
    rw [e4, smul_sub, smul_smul, inv_mul_cancel₀ hν0, one_smul, Matrix.smul_mul]
  rw [e3, len_smul, norm_inv, hνn]
  have h7 : ((e : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt e.isLt
  have h8 : 0 ≤ √(d : ℝ) * (7 / 2 * ε) := mul_nonneg hd (by linarith)
  have h9 := h6.trans (mul_le_mul_of_nonneg_right h7 h8)
  calc (‖1 - ω‖ / 2)⁻¹ * len (ask N (fun α => keep (w α)) e * colMat L - ν • colMat L)
      ≤ (‖1 - ω‖ / 2)⁻¹ * (N * (√(d : ℝ) * (7 / 2 * ε))) :=
        mul_le_mul_of_nonneg_left h9 (inv_nonneg.2 (by linarith))
    _ = 7 * N * ε / ‖1 - ω‖ * √(d : ℝ) := by
        rw [inv_div]
        ring

/-- The good rows of the new list are finely cut, compared with the pieces. -/
theorem phaseCut_fine (hv : IsOrth v a) (ν : ℂ) (x w : Fin N → UMat d) (h : ι) (M : Matrix (Vx d) (Vx d) ℂ) :
    ∑ q ∈ rows N a h, fsq (M * vecM (phaseCut ν v x w q)) ≤ 3 * ‖ν⁻¹‖ ^ 2 / N * a h * fsq M := by
  obtain ⟨T, hT⟩ : ∃ T : Fin N → Matrix (Vx d) (Vx d) ℂ, T = fun e => ν⁻¹ • ask N (fun α => keep (w α)) e :=
    ⟨_, rfl⟩
  have hN : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg N)
  have hah := (hv.pos h).le
  have h1 : ∀ e y p, fsq (M * vecM (phaseCut ν v x w (e, (y, p))))
      = (N : ℝ)⁻¹ * fsq (M * T e * Lm (cube v y * (x e : Mat d)) * vecM (cube v p)) := fun e y p => by
    have h2 : vecM (around1 (x e : Mat d) v (y, p)) = Lm (cube v y * (x e : Mat d)) * vecM (cube v p) :=
      (Lm_mul_vecM _ _).symm
    have h3 : ν⁻¹ • ask N (fun α => keep (w α)) e = T e := by rw [hT]
    rw [phaseCut, fsq_mul_lavg, vecM_app, h2, h3, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  -- fix the switch and the first three factors
  have h3 : ∀ e y, ∑ p ∈ low a h, fsq (M * vecM (phaseCut ν v x w (e, (y, p))))
      ≤ (N : ℝ)⁻¹ * (3 * a h * fsq (M * T e * Lm (cube v y))) := fun e y => by
    have h4 : fsq (M * T e * Lm (cube v y * (x e : Mat d))) = fsq (M * T e * Lm (cube v y)) := by
      rw [Lm_mul, ← Matrix.mul_assoc]
      exact fsq_mul_coiso (by rw [Lm_conj, ← Lm_mul, coe_mul_conjTranspose, Lm_one]) _
    simp only [h1]
    rw [← Finset.mul_sum, ← h4]
    exact mul_le_mul_of_nonneg_left (sum_low_le hv _ h) hN
  -- the first three factors form a full list
  have h5 : ∀ e, ∑ y, (N : ℝ)⁻¹ * (3 * a h * fsq (M * T e * Lm (cube v y)))
      = (N : ℝ)⁻¹ * (3 * a h * fsq (M * T e)) := fun e => by
    have h7 : ∑ y, fsq (M * T e * Lm (cube v y)) = fsq (M * T e) :=
      sum_fsq_mul_right (fun y => Lm (cube v y)) (sum_Lm_mul_conj (full_cube hv.full).2) (M * T e)
    rw [← Finset.mul_sum, ← Finset.mul_sum, h7]
  -- the checks tell the switches apart
  have h6 : ∑ e, fsq (M * T e) ≤ ‖ν⁻¹‖ ^ 2 * fsq M := by
    have h7 : ∀ e, fsq (M * T e) = ‖ν⁻¹‖ ^ 2 * fsq (M * ask N (fun α => keep (w α)) e) := fun e => by
      rw [hT, Matrix.mul_smul, fsq_smul]
    simp only [h7]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_ask N _ (fun α => isHalf_keep (w α)) M) (sq_nonneg _)
  calc ∑ q ∈ rows N a h, fsq (M * vecM (phaseCut ν v x w q))
      = ∑ e, ∑ y, ∑ p ∈ low a h, fsq (M * vecM (phaseCut ν v x w (e, (y, p)))) := by
        rw [rows, Finset.sum_product]
        exact Finset.sum_congr rfl fun e _ => Finset.sum_product _ _ _
    _ ≤ ∑ e, ∑ y, (N : ℝ)⁻¹ * (3 * a h * fsq (M * T e * Lm (cube v y))) :=
        Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun y _ => h3 e y
    _ = (N : ℝ)⁻¹ * (3 * a h * ∑ e, fsq (M * T e)) := by
        simp only [h5]
        rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (N : ℝ)⁻¹ * (3 * a h * (‖ν⁻¹‖ ^ 2 * fsq M)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6 (mul_nonneg zero_le_three hah)) hN
    _ = 3 * ‖ν⁻¹‖ ^ 2 / N * a h * fsq M := by ring

/-- (d) of the text, for lists of norm at most `2`. -/
theorem sc_lip_two (hv : IsOrth v a) {D E : κ → Mat d} (hD : lnorm D ≤ 2) (hE : lnorm E ≤ 2) :
    sc v a (cov D) ≤ sc v a (cov E) + 4 * d * lnorm (D - E) := by
  have key : ∀ {Z : κ → Mat d}, lnorm Z ≤ 2 → fsq (colMat Z) ≤ 2 ^ 2 * d := fun {Z} hZ => by
    rw [fsq_col, sum_fsq_eq, ← lnorm_sq, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (lnorm_nonneg Z) hZ 2) (Nat.cast_nonneg d)
  have h1 := score_lip (R := fun i => Rm (v i)) (a := a) (sum_Rm_conj_mul hv.right) hv.pos
    (n := 2 ^ 2 * (d : ℝ)) (D := colMat D) (E := colMat E) (key hD) (key hE)
  have h2 : √(fsq (colMat D - colMat E)) = √(d : ℝ) * lnorm (D - E) := len_col (D - E)
  have h3 : √(2 ^ 2 * (d : ℝ)) = 2 * √(d : ℝ) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq zero_le_two]
  have h4 : 2 * (2 * √(d : ℝ)) * (√(d : ℝ) * lnorm (D - E)) = 4 * d * lnorm (D - E) := by
    calc 2 * (2 * √(d : ℝ)) * (√(d : ℝ) * lnorm (D - E)) = 4 * (√(d : ℝ) * √(d : ℝ)) * lnorm (D - E) := by ring
      _ = 4 * d * lnorm (D - E) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) d)]
  rw [h2, h3, h4, ← cov_eq, ← cov_eq] at h1
  exact h1

/-- The numbers of the last step. -/
theorem numbers_phase {t δ : ℝ} (ht : 0 < t) (hδ : 0 ≤ δ) :
    5 / 8 - t - 2 * δ ≤ 1 / (1 + t) * (5 / 8 - 2 * δ) := by
  have h1 : 0 < 1 + t := by linarith
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ h1]
  nlinarith [mul_nonneg ht.le hδ, sq_nonneg t]

/-- **Hidden switches are noticed**, when all of them are multiplied by the same scalar `ω`. -/
theorem notice_phase (hN : 0 < N) (hv : IsOrth v a) {Y : κ → Mat d} (hvY : cov v = cov Y) {x w : Fin N → UMat d} {ε : ℝ}
    {ω : ℂ} (hω : ‖ω‖ = 1) (hω1 : ω ≠ 1) (hw : ∀ e, lnorm (lconj (w e) Y - Y) ≤ ε)
    (hself : ∀ e, mnorm (((w e * x e * (w e)⁻¹ : UMat d) : Mat d) - ω • (x e : Mat d)) ≤ ε)
    (hother : ∀ e f, f ≠ e → mnorm (((w e * x f * (w e)⁻¹ : UMat d) : Mat d) - (x f : Mat d)) ≤ ε)
    (hδ : 7 * N * ε / ‖1 - ω‖ ≤ 1) :
    d * (5 / 8 - 12 / (N * ‖1 - ω‖ ^ 2) - 7 * (7 * N * ε / ‖1 - ω‖)) ≤ sc v a (cov (hidden x Y)) := by
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hε : 0 ≤ ε := (lnorm_nonneg _).trans (hw ⟨0, hN⟩)
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hω2 : 0 < ‖1 - ω‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hω1))
  rw [← cov_hidden_congr x hvY]
  obtain ⟨δ, hδe⟩ : ∃ δ, δ = 7 * N * ε / ‖1 - ω‖ := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 12 / (N * ‖1 - ω‖ ^ 2) := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := by rw [hδe]; positivity
  have ht0 : 0 < t := by rw [ht]; positivity
  -- remove the errors
  have h1 := hidden_sub_phaseCut_le hv.full hω hω1 hε
    (fun e => (lnorm_lconj_sub_congr hvY (w e)).le.trans (hw e)) hself hother
  rw [← hδe] at h1 hδ
  rw [← hδe, ← ht]
  obtain ⟨P, hP⟩ : ∃ P, P = phaseCut ((1 - ω) / 2) v x w := ⟨_, rfl⟩
  have hfine := phaseCut_fine hv ((1 - ω) / 2) x w
  have ht' : 3 * ‖((1 - ω) / 2)⁻¹‖ ^ 2 / N = t := by
    rw [norm_inv, norm_half, ht]
    field_simp
    ring
  rw [← hP] at h1 hfine
  rw [ht'] at hfine
  have hH : lnorm (hidden x v) ≤ 1 := (full_hidden x hv.full).bdd.lnorm_le
  have hP2 : lnorm P ≤ 2 := by
    have h2 := lnorm_le_add P (hidden x v)
    rw [lnorm_sub_rev] at h2
    linarith
  have h2 := sc_lip_two hv hP2 (hH.trans one_le_two)
  rw [lnorm_sub_rev] at h2
  -- finely cut parts are expensive
  have h3 := finely_cut_le (v := v) P (rows N a) ht0 hfine
  have h4 := weight_sub_le hv (rows N a) P hH
  have h5 := weight_hidden hv hN x
  have h6 := mul_le_mul_of_nonneg_left h1 hd
  have h7 : (d : ℝ) * (5 / 8 - 2 * δ) ≤ ∑ h, ∑ q ∈ rows N a h, fsq (P q * v h) := by linarith
  have h8 : 0 ≤ 1 / (1 + t) := by positivity
  have h9 := mul_le_mul_of_nonneg_left h7 h8
  have h10 := mul_le_mul_of_nonneg_left (numbers_phase ht0 hδ0) hd
  have h11 := mul_nonneg hd hδ0
  linarith

end

end GroupApproximation.TwoTapes.Perfect
