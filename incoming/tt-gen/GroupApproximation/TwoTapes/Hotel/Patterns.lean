import GroupApproximation.TwoTapes.Hotel.Calm
import GroupApproximation.TwoTapes.Hotel.Notice

/-!
# Hidden switches are noticed: five switches, 32 patterns

This is the proposition "Hidden switches are noticed" in the form that it has since version 14 of the paper
`notes/short-proof/lamps.tex`, with the printed proof: `m_Y(YYYQYYY) ≥ 4/7 - 30 √ε`, where `Q` is the mixture of `32`
unitary matrices, one for each pattern of five switches.  A pattern is a function `b : Fin 5 → Bool`; `b α = true`
says that the switch `α` is used.  As in `Notice.lean`, `v` is an orthogonal list with squared norms `a`, that is, the
pieces of a full symmetric list `Y`, and `sc v a (cov Z)` is `d` times the score `m_Y(Z)` of the text.

* `answers`: the projections `P_1 ⋯ P_n` for the answers to `n` questions; `sum_answers` is the theorem of Pythagoras,
  used at each question, and `answers_close` says that the errors add up;
* `pureList`: the list `H'` of the text, in which every member gives exactly the right answers (Step 3);
* `pureList_fine`: its good rows are cut `2 ^ n` times finer (Step 2);
* `notice_patterns`: the proposition (Step 4), with property (d) in the form `abs_sc_sub_le`.

Step 1 is `five_eighths_le` in `Paths.lean`.  `notice` in `Notice.lean` is the older proposition, with one check for
each of `N` switches.

`Thirteen.paperGroup_theorem_as_in_text` in `PaperWeigh.lean` uses this file.  `Thirteen.paperGroup_theorem` does
not: its proof follows version 13 of the paper.
-/

namespace GroupApproximation.TwoTapes.Hotel

open Matrix
open scoped ComplexOrder

set_option linter.unusedSectionVars false

noncomputable section

/-! ### The questions -/

section general

variable {k m κ : Type*} [Fintype k] [Fintype m] [Fintype κ] [DecidableEq m]

/-- What gives the answer `b` to one question: `P` keeps what answers "plus", and `1 - P` what answers "minus". -/
def answer (P : Matrix m m ℂ) : Bool → Matrix m m ℂ
  | true => 1 - P
  | false => P

theorem isProj_answer {P : Matrix m m ℂ} (hP : IsProj P) : ∀ b, IsProj (answer P b)
  | true => hP.compl
  | false => hP

/-- `P_1 ⋯ P_n`: what gives the answers `b` to all `n` questions. -/
def answers : ∀ n : ℕ, (Fin n → Matrix m m ℂ) → (Fin n → Bool) → Matrix m m ℂ
  | 0, _, _ => 1
  | n + 1, P, b => answer (P 0) (b 0) * answers n (fun j => P j.succ) fun j => b j.succ

theorem answers_zero (P : Fin 0 → Matrix m m ℂ) (b : Fin 0 → Bool) : answers 0 P b = 1 := rfl

theorem answers_succ {n : ℕ} (P : Fin (n + 1) → Matrix m m ℂ) (b : Fin (n + 1) → Bool) :
    answers (n + 1) P b = answer (P 0) (b 0) * answers n (fun j => P j.succ) fun j => b j.succ := rfl

theorem answers_cons {n : ℕ} (P : Fin (n + 1) → Matrix m m ℂ) (c : Bool) (b : Fin n → Bool) :
    answers (n + 1) P (Fin.cons (α := fun _ => Bool) c b) = answer (P 0) c * answers n (fun j => P j.succ) b := rfl

/-- The theorem of Pythagoras, used at each question: the `2 ^ n` parts of `M` have together the length of `M`. -/
theorem sum_answers : ∀ (n : ℕ) (P : Fin n → Matrix m m ℂ), (∀ i, IsProj (P i)) → ∀ M : Matrix k m ℂ,
    ∑ b, fsq (M * answers n P b) = fsq M
  | 0, P, _, M => by
    rw [Fintype.sum_unique, answers_zero, Matrix.mul_one]
  | n + 1, P, hP, M => by
    have h1 : ∀ c, ∑ b : Fin n → Bool, fsq (M * answers (n + 1) P (Fin.cons (α := fun _ => Bool) c b))
        = fsq (M * answer (P 0) c) := fun c => by
      rw [← sum_answers n (fun j => P j.succ) (fun j => hP j.succ) (M * answer (P 0) c)]
      exact Finset.sum_congr rfl fun b _ => by rw [answers_cons, Matrix.mul_assoc]
    have h2 : ∑ b, fsq (M * answers (n + 1) P b)
        = ∑ c : Bool, ∑ b : Fin n → Bool, fsq (M * answers (n + 1) P (Fin.cons (α := fun _ => Bool) c b)) := by
      rw [← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Bool) _ _ fun _ => rfl).symm
    have h3 : fsq (M * (1 - P 0)) + fsq (M * P 0) = fsq M := by
      rw [add_comm]
      exact (hP 0).split M
    rw [h2, Finset.sum_congr rfl fun c _ => h1 c, Fintype.sum_bool]
    exact h3

theorem answers_mul_le : ∀ (n : ℕ) (P : Fin n → Matrix m m ℂ), (∀ i, IsProj (P i)) → ∀ (b : Fin n → Bool)
    (X : Matrix m κ ℂ), fsq (answers n P b * X) ≤ fsq X
  | 0, P, _, b, X => by rw [answers_zero, Matrix.one_mul]
  | n + 1, P, hP, b, X => by
    rw [answers_succ, Matrix.mul_assoc]
    exact ((isProj_answer (hP 0) (b 0)).mul_le _).trans
      (answers_mul_le n (fun j => P j.succ) (fun j => hP j.succ) (fun j => b j.succ) X)

/-- If every single projection changes `C` by at most `r`, then all of them together change it by at most `n r`. -/
theorem answers_close {r : ℝ} (C : Matrix m κ ℂ) : ∀ (n : ℕ) (P : Fin n → Matrix m m ℂ), (∀ i, IsProj (P i)) →
    ∀ b : Fin n → Bool, (∀ α, len (answer (P α) (b α) * C - C) ≤ r) → len (answers n P b * C - C) ≤ n * r
  | 0, P, _, b, _ => by
    rw [answers_zero, Matrix.one_mul, sub_self, len, fsq_zero, Real.sqrt_zero, Nat.cast_zero, zero_mul]
  | n + 1, P, hP, b, h => by
    have h1 := answers_close C n (fun j => P j.succ) (fun j => hP j.succ) (fun j => b j.succ) fun α => h α.succ
    have h2 : len (answer (P 0) (b 0) * (answers n (fun j => P j.succ) (fun j => b j.succ) * C - C))
        ≤ len (answers n (fun j => P j.succ) (fun j => b j.succ) * C - C) :=
      Real.sqrt_le_sqrt ((isProj_answer (hP 0) (b 0)).mul_le _)
    have e : answers (n + 1) P b * C - C
        = answer (P 0) (b 0) * (answers n (fun j => P j.succ) (fun j => b j.succ) * C - C)
          + (answer (P 0) (b 0) * C - C) := by
      rw [answers_succ, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    rw [e, Nat.cast_add, Nat.cast_one]
    refine (len_add_le _ _).trans ?_
    linarith [h 0]

end general

variable {d : ℕ} {ι κ A : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype A] {v : ι → Mat d} {a : ι → ℝ}

/-! ### Mixtures over any finite set -/

theorem mix_apply (X : A → κ → Mat d) (e : A) (q : κ) :
    lavg X (e, q) = (((√(Fintype.card A : ℝ))⁻¹ : ℝ) : ℂ) • X e q :=
  rsmul_eq ((√(Fintype.card A : ℝ))⁻¹) (X e q)

theorem fsq_mix_mul (X : A → κ → Mat d) (e : A) (q : κ) (B : Mat d) :
    fsq (lavg X (e, q) * B) = (Fintype.card A : ℝ)⁻¹ * fsq (X e q * B) := by
  rw [mix_apply, Matrix.smul_mul, fsq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_sqrt_card_sq]

theorem fsq_mul_mix (M : Matrix (Vx d) (Vx d) ℂ) (X : A → κ → Mat d) (e : A) (q : κ) :
    fsq (M * vecM (lavg X (e, q))) = (Fintype.card A : ℝ)⁻¹ * fsq (M * vecM (X e q)) := by
  have h : vecM (lavg X (e, q)) = (((√(Fintype.card A : ℝ))⁻¹ : ℝ) : ℂ) • vecM (X e q) := by
    rw [mix_apply]
    rfl
  rw [h, Matrix.mul_smul, fsq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_sqrt_card_sq]

/-- The part `H_h` of the list `H`: the members `y x p`, with `p` in a good row that ends with `h`. -/
def goodPart (A : Type*) [Fintype A] (a : ι → ℝ) (h : ι) : Finset (A × (((ι × ι) × ι) × ((ι × ι) × ι))) :=
  Finset.univ ×ˢ (Finset.univ ×ˢ low a h)

/-- In `H`, the good rows have at least `5/8` of the weight. -/
theorem weight_goodPart [Nonempty A] (hv : IsOrth v a) (x : A → UMat d) :
    5 / 8 * (d : ℝ) ≤ ∑ h, ∑ q ∈ goodPart A a h, fsq (hidden x v q * v h) := by
  refine (five_eighths_le hv).trans_eq (Finset.sum_congr rfl fun h _ => ?_)
  have hN0 : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h1 : ∀ e y p, fsq (hidden x v (e, (y, p)) * v h)
      = (Fintype.card A : ℝ)⁻¹ * fsq (cube v y * ((x e : Mat d) * (cube v p * v h))) := fun e y p => by
    have h2 : around1 (x e : Mat d) v (y, p) * v h = cube v y * ((x e : Mat d) * (cube v p * v h)) := by
      show cube v y * (x e : Mat d) * cube v p * v h = _
      simp only [Matrix.mul_assoc]
    rw [hidden, fsq_mix_mul, h2]
  have h3 : ∀ e, ∑ y, ∑ p ∈ low a h, fsq (hidden x v (e, (y, p)) * v h)
      = (Fintype.card A : ℝ)⁻¹ * ∑ p ∈ low a h, fsq (cube v p * v h) := fun e => by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [h1]
    rw [← Finset.mul_sum, sum_fsq_mul_list (full_cube hv.full).1, fsq_iso_mul (coe_conjTranspose_mul (x e))]
  have h4 : ∑ q ∈ goodPart A a h, fsq (hidden x v q * v h)
      = ∑ e, ∑ y, ∑ p ∈ low a h, fsq (hidden x v (e, (y, p)) * v h) := by
    rw [goodPart, Finset.sum_product]
    exact Finset.sum_congr rfl fun e _ =>
      Finset.sum_product Finset.univ (low a h) fun q => fsq (hidden x v (e, q) * v h)
  calc ∑ p ∈ low a h, fsq (cube v p * v h)
      = ∑ _e : A, (Fintype.card A : ℝ)⁻¹ * ∑ p ∈ low a h, fsq (cube v p * v h) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel_left₀ hN0]
    _ = ∑ e, ∑ y, ∑ p ∈ low a h, fsq (hidden x v (e, (y, p)) * v h) :=
        Finset.sum_congr rfl fun e _ => (h3 e).symm
    _ = ∑ q ∈ goodPart A a h, fsq (hidden x v q * v h) := h4.symm

/-! ### Step 3. The list with the right answers -/

variable {n : ℕ}

/-- The list `H'` of the text: the member `u = y x_b p` of `YYYQYYY` is replaced by `P_1 ⋯ P_n u`, where `P_α` keeps
what gives the answer `b α` to the question `α`. -/
def pureList (v : ι → Mat d) (x : (Fin n → Bool) → UMat d) (w : Fin n → UMat d) :
    (Fin n → Bool) × (((ι × ι) × ι) × ((ι × ι) × ι)) → Mat d :=
  lavg fun b => app (answers n (fun α => keep (w α)) b) (around1 (x b : Mat d) v)

/-- A check that nearly leaves `x` and the list `v` alone nearly leaves `YYYxYYY` alone. -/
theorem keep_close (hv : Full v) {w x : UMat d} {ε : ℝ} (hwh : (w : Mat d)ᴴ = (w : Mat d))
    (hw : lnorm (lconj w v - v) ≤ ε)
    (hx : mnorm ((w : Mat d) * (x : Mat d) * (w : Mat d) - (x : Mat d)) ≤ ε) :
    len (keep w * colMat (around1 (x : Mat d) v) - colMat (around1 (x : Mat d) v)) ≤ √(d : ℝ) * (7 / 2 * ε) := by
  have hd : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  have h2 : lnorm (lconj w (around1 (x : Mat d) v) - around1 (x : Mat d) v) ≤ 7 * ε := by
    rw [lconj_around1]
    have h3 := around1_close ((w * x * w⁻¹ : UMat d) : Mat d) x (hv.lconj w).bdd hv.bdd
    rw [← coe_conj hwh] at hx
    linarith
  rw [keep_sub, len_half, len_col]
  linarith [mul_le_mul_of_nonneg_left h2 hd]

/-- A check that nearly turns `x` into its negative, and nearly leaves the list `v` alone, nearly turns `YYYxYYY` into
its negative. -/
theorem keep_small (hv : Full v) {w x : UMat d} {ε : ℝ} (hwh : (w : Mat d)ᴴ = (w : Mat d))
    (hw : lnorm (lconj w v - v) ≤ ε)
    (hx : mnorm ((w : Mat d) * (x : Mat d) * (w : Mat d) + (x : Mat d)) ≤ ε) :
    len (keep w * colMat (around1 (x : Mat d) v)) ≤ √(d : ℝ) * (7 / 2 * ε) := by
  have hd : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  have h2 : lnorm (lconj w (around1 (x : Mat d) v) + around1 (x : Mat d) v) ≤ 7 * ε := by
    have h3 := around1_close (-((w * x * w⁻¹ : UMat d) : Mat d)) x (hv.lconj w).bdd hv.bdd
    have e1 : lconj w (around1 (x : Mat d) v) + around1 (x : Mat d) v
        = -(around1 (-((w * x * w⁻¹ : UMat d) : Mat d)) (lconj w v) - around1 (x : Mat d) v) := by
      rw [lconj_around1, around1_neg]
      abel
    have e2 : -((w * x * w⁻¹ : UMat d) : Mat d) - (x : Mat d)
        = -((w : Mat d) * (x : Mat d) * (w : Mat d) + (x : Mat d)) := by
      rw [coe_conj hwh]
      abel
    have e3 : mnorm (-((w : Mat d) * (x : Mat d) * (w : Mat d) + (x : Mat d)))
        = mnorm ((w : Mat d) * (x : Mat d) * (w : Mat d) + (x : Mat d)) := by
      rw [← zero_sub, mnorm_sub_rev, sub_zero]
    rw [e2, e3] at h3
    rw [e1, lnorm_neg]
    linarith
  rw [keep_col, len_half, len_col]
  linarith [mul_le_mul_of_nonneg_left h2 hd]

/-- `H'` is close to `H`. -/
theorem hidden_sub_pureList_le (hv : Full v) {x : (Fin n → Bool) → UMat d} {w : Fin n → UMat d} {ε : ℝ}
    (hε : 0 ≤ ε)
    (hwh : ∀ α, (w α : Mat d)ᴴ = (w α : Mat d)) (hw : ∀ α, lnorm (lconj (w α) v - v) ≤ ε)
    (hminus : ∀ α b, b α = true → mnorm ((w α : Mat d) * (x b : Mat d) * (w α : Mat d) + (x b : Mat d)) ≤ ε)
    (hplus : ∀ α b, b α = false → mnorm ((w α : Mat d) * (x b : Mat d) * (w α : Mat d) - (x b : Mat d)) ≤ ε) :
    lnorm (hidden x v - pureList v x w) ≤ n * (7 / 2 * ε) := by
  have hr : 0 ≤ (n : ℝ) * (7 / 2 * ε) := mul_nonneg (Nat.cast_nonneg n) (mul_nonneg (by norm_num) hε)
  rw [hidden, pureList]
  refine lnorm_lavg_sub_le hr fun b => ?_
  rw [lnorm_sub_rev]
  -- each question alone
  have h1 : ∀ α, len (answer (keep (w α)) (b α) * colMat (around1 (x b : Mat d) v) - colMat (around1 (x b : Mat d) v))
      ≤ √(d : ℝ) * (7 / 2 * ε) := by
    intro α
    cases hb : b α
    · exact keep_close hv (hwh α) (hw α) (hplus α b hb)
    · have e : answer (keep (w α)) true * colMat (around1 (x b : Mat d) v) - colMat (around1 (x b : Mat d) v)
          = -(keep (w α) * colMat (around1 (x b : Mat d) v)) := by
        have e0 : answer (keep (w α)) true = 1 - keep (w α) := rfl
        rw [e0, Matrix.sub_mul, Matrix.one_mul]
        abel
      rw [e, len_neg]
      exact keep_small hv (hwh α) (hw α) (hminus α b hb)
  -- the errors add up
  have h2 := answers_close (colMat (around1 (x b : Mat d) v)) n (fun α => keep (w α))
    (fun α => isProj_keep (hwh α)) b h1
  refine lnorm_le_of_len hr ?_
  have e : colMat (app (answers n (fun α => keep (w α)) b) (around1 (x b : Mat d) v) - around1 (x b : Mat d) v)
      = answers n (fun α => keep (w α)) b * colMat (around1 (x b : Mat d) v) - colMat (around1 (x b : Mat d) v) := rfl
  rw [e]
  refine h2.trans_eq ?_
  ring

theorem lnorm_pureList_le (hv : Full v) {x : (Fin n → Bool) → UMat d} {w : Fin n → UMat d}
    (hwh : ∀ α, (w α : Mat d)ᴴ = (w α : Mat d)) : lnorm (pureList v x w) ≤ 1 := by
  rw [pureList]
  refine lnorm_lavg_le zero_le_one fun b => lnorm_le_of_len zero_le_one ?_
  rw [colMat_app]
  have h1 : len (answers n (fun α => keep (w α)) b * colMat (around1 (x b : Mat d) v))
      ≤ len (colMat (around1 (x b : Mat d) v)) :=
    Real.sqrt_le_sqrt (answers_mul_le n _ (fun α => isProj_keep (hwh α)) b _)
  refine h1.trans ?_
  rw [len_col, mul_comm (√(d : ℝ))]
  exact mul_le_mul_of_nonneg_right (full_around1 (x b) hv).bdd.lnorm_le (Real.sqrt_nonneg _)

/-! ### Step 2. The patterns cut finely -/

/-- No direction contains much of the good rows of `H'`. -/
theorem pureList_fine (hv : IsOrth v a) (x : (Fin n → Bool) → UMat d) {w : Fin n → UMat d}
    (hwh : ∀ α, (w α : Mat d)ᴴ = (w α : Mat d)) (h : ι) (M : Matrix (Vx d) (Vx d) ℂ) :
    ∑ q ∈ goodPart (Fin n → Bool) a h, fsq (M * vecM (pureList v x w q))
      ≤ 3 / Fintype.card (Fin n → Bool) * a h * fsq M := by
  obtain ⟨T, hT⟩ : ∃ T : (Fin n → Bool) → Matrix (Vx d) (Vx d) ℂ, T = answers n fun α => keep (w α) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (Fintype.card (Fin n → Bool) : ℝ)⁻¹ := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact inv_nonneg.2 (Nat.cast_nonneg _)
  have h1 : ∀ b y p, fsq (M * vecM (pureList v x w (b, (y, p))))
      = c * fsq (M * T b * Lm (cube v y * (x b : Mat d)) * vecM (cube v p)) := fun b y p => by
    have h2 : vecM (around1 (x b : Mat d) v (y, p)) = Lm (cube v y * (x b : Mat d)) * vecM (cube v p) :=
      (Lm_mul_vecM _ _).symm
    rw [pureList, fsq_mul_mix, vecM_app, h2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hT, ← hc]
  -- one pattern: fix `b` and the first three factors
  have h3 : ∀ b y, ∑ p ∈ low a h, fsq (M * vecM (pureList v x w (b, (y, p))))
      ≤ c * (3 * a h * fsq (M * T b * Lm (cube v y))) := fun b y => by
    have h4 : fsq (M * T b * Lm (cube v y * (x b : Mat d))) = fsq (M * T b * Lm (cube v y)) := by
      rw [Lm_mul, ← Matrix.mul_assoc]
      exact fsq_mul_coiso (by rw [Lm_conj, ← Lm_mul, coe_mul_conjTranspose, Lm_one]) _
    simp only [h1]
    rw [← Finset.mul_sum, ← h4]
    exact mul_le_mul_of_nonneg_left (sum_low_le hv _ h) hc0
  -- the first three factors form a full list
  have h5 : ∀ b, ∑ y, c * (3 * a h * fsq (M * T b * Lm (cube v y))) = c * (3 * a h * fsq (M * T b)) := fun b => by
    have h7 : ∑ y, fsq (M * T b * Lm (cube v y)) = fsq (M * T b) :=
      sum_fsq_mul_right (fun y => Lm (cube v y)) (sum_Lm_mul_conj (full_cube hv.full).2) (M * T b)
    rw [← Finset.mul_sum, ← Finset.mul_sum, h7]
  -- all patterns: the answers tell them apart
  have h6 : ∑ b, fsq (M * T b) = fsq M := by
    rw [hT]
    exact sum_answers n _ (fun α => isProj_keep (hwh α)) M
  calc ∑ q ∈ goodPart (Fin n → Bool) a h, fsq (M * vecM (pureList v x w q))
      = ∑ b, ∑ y, ∑ p ∈ low a h, fsq (M * vecM (pureList v x w (b, (y, p)))) := by
        rw [goodPart, Finset.sum_product]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_product _ _ _
    _ ≤ ∑ b, ∑ y, c * (3 * a h * fsq (M * T b * Lm (cube v y))) :=
        Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun y _ => h3 b y
    _ = c * (3 * a h * ∑ b, fsq (M * T b)) := by
        simp only [h5]
        rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ = 3 / Fintype.card (Fin n → Bool) * a h * fsq M := by
        rw [h6, hc]
        ring

/-! ### Step 4. The proposition -/

/-- **Hidden switches are noticed.**  `Y` is a full symmetric list and `v` its list of pieces, with squared norms `a`.
The checks `w α` are unitary and Hermitian, and the patterns `x b` are unitary.  Each check moves `Y` by at most `ε`;
it turns `x b` into its negative up to `ε` if the switch `α` is used in the pattern `b`, and it leaves `x b` alone up to
`ε` if not.  Then the score of `YYYQYYY` is at least `4/7 - 30 √ε`, times `d`. -/
theorem notice_patterns (hv : IsOrth v a) {Y : κ → Mat d} (hvY : cov v = cov Y) {x : (Fin 5 → Bool) → UMat d}
    {w : Fin 5 → UMat d} {ε : ℝ} (hε : ε ≤ 1 / 1000) (hwh : ∀ α, (w α : Mat d)ᴴ = (w α : Mat d))
    (hw : ∀ α, lnorm (lconj (w α) Y - Y) ≤ ε)
    (hminus : ∀ α b, b α = true → mnorm ((w α : Mat d) * (x b : Mat d) * (w α : Mat d) + (x b : Mat d)) ≤ ε)
    (hplus : ∀ α b, b α = false → mnorm ((w α : Mat d) * (x b : Mat d) * (w α : Mat d) - (x b : Mat d)) ≤ ε) :
    d * (4 / 7 - 30 * √ε) ≤ sc v a (cov (hidden x Y)) := by
  have hε0 : 0 ≤ ε := (lnorm_nonneg _).trans (hw 0)
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hcard : (Fintype.card (Fin 5 → Bool) : ℝ) = 32 := by
    have h : Fintype.card (Fin 5 → Bool) = 32 := by simp
    rw [h]
    norm_num
  rw [← cov_hidden_congr x hvY]
  -- `H'` is close to `H`
  have h1 : lnorm (hidden x v - pureList v x w) ≤ 20 * ε := by
    have h := hidden_sub_pureList_le (x := x) hv.full hε0 hwh
      (fun α => (lnorm_lconj_sub_congr hvY (w α)).le.trans (hw α)) hminus hplus
    have h5 : ((5 : ℕ) : ℝ) = 5 := by norm_num
    rw [h5] at h
    linarith
  have hH : lnorm (hidden x v) ≤ 1 := (full_hidden x hv.full).bdd.lnorm_le
  have hH' : lnorm (pureList v x w) ≤ 1 := lnorm_pureList_le hv.full hwh
  -- property (d)
  have h2 := (abs_le.1 (abs_sc_sub_le hv hH hH')).1
  -- property (e), with the list `H'`
  have h3 := finely_cut_le (v := v) (pureList v x w) (goodPart (Fin 5 → Bool) a) (t := 3 / 32) (by norm_num)
    (fun h M => by
      have h4 := pureList_fine hv x hwh h M
      rwa [hcard] at h4)
  -- the weight of the good rows
  have h5 := weight_goodPart hv x
  have h6 := weight_sub_le hv (goodPart (Fin 5 → Bool) a) (pureList v x w) hH
  obtain ⟨W, hW⟩ : ∃ W, W = ∑ h, ∑ q ∈ goodPart (Fin 5 → Bool) a h, fsq (pureList v x w q * v h) := ⟨_, rfl⟩
  rw [← hW] at h3 h6
  -- the numbers
  have hs : 0 ≤ √ε := Real.sqrt_nonneg ε
  have h7 : √(lnorm (hidden x v - pureList v x w)) ≤ 9 / 2 * √ε := by
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    rw [mul_pow, Real.sq_sqrt hε0]
    linarith
  have h8 : ε ≤ √ε * (1 / 20) := by
    have h9 : √ε ≤ 1 / 20 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    calc ε = √ε * √ε := (Real.mul_self_sqrt hε0).symm
      _ ≤ √ε * (1 / 20) := mul_le_mul_of_nonneg_left h9 hs
  have h10 := mul_le_mul_of_nonneg_left h7 hd
  have h11 := mul_le_mul_of_nonneg_left h8 hd
  have h12 := mul_le_mul_of_nonneg_left h1 hd
  have h13 : 0 ≤ d * √ε := mul_nonneg hd hs
  have h14 : 1 / (1 + 3 / 32) * W = 32 / 35 * W := by norm_num
  rw [h14] at h3
  linarith

end

end GroupApproximation.TwoTapes.Hotel
