import GroupApproximation.TwoTapes.Hotel.Paths
import GroupApproximation.TwoTapes.Near
import GroupApproximation.TwoTapes.NearFit

/-!
# Hidden switches are noticed

For matrices of any size `d`: `m_Y(YYYQYYY) ≥ 5/8 - 2/N - 16 N ε`, where `Q` is the mixture of `N` switches.
`v` is an orthogonal list with squared norms `a`, that is, the pieces of a full symmetric list `Y`.  Let `R_i` be the right
multiplication by `v i`.  The score `m_Y(Z)` says how badly `R_i` can be predicted on the members of `Z`: it is the least value
of `∑ i, (∑ q, |(R_i - F_i) (Z q)| ^ 2 + a i * |F_i| ^ 2)` over all linear rules `F_i`, in normalised norms.  Here norms are plain,
so `sc v a (cov Z)` is `d * m_Y(Z)`.

* `sc_lip'`: the score is Lipschitz, `|m_X(Z) - m_X(Z')| ≤ 2 |Z - Z'|` for lists of norm at most `1`;
* `finely_cut_le`: finely cut parts are expensive;
* `ask`: we ask a matrix the questions `w 0, w 1, …` until one of them is answered by "minus"; `sum_ask_le` is
  the theorem of Pythagoras for this, and `ask_close` says that small errors add up;
* `cutList`: a list `H'` close to `YYYQYYY`, in which the switches are told apart without errors;
* `cutList_fine`: the good rows of `H'` are cut `N` times finer (Step 2);
* `notice`: the proposition.
-/

namespace GroupApproximation.TwoTapes.Hotel

open Matrix
open scoped ComplexOrder

set_option linter.unusedSectionVars false

noncomputable section

/-! ### The length of a matrix -/

section general

variable {k l m κ : Type*} [Fintype k] [Fintype l] [Fintype m] [Fintype κ]

/-- The plain Hilbert--Schmidt norm. -/
def len (M : Matrix k l ℂ) : ℝ := √(fsq M)

theorem len_add_le (A B : Matrix k l ℂ) : len (A + B) ≤ len A + len B := by
  refine Real.sqrt_le_iff.2 ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rw [len, len, fsq_add, add_sq, Real.sq_sqrt (fsq_nonneg A), Real.sq_sqrt (fsq_nonneg B)]
  linarith [ip_le A B]

theorem len_neg (A : Matrix k l ℂ) : len (-A) = len A := by rw [len, fsq_neg, len]

theorem len_half (A : Matrix k l ℂ) : len (((1 / 2 : ℝ) : ℂ) • A) = 1 / 2 * len A := by
  rw [len, fsq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2), len]

theorem rsmul_eq (r : ℝ) (M : Matrix k l ℂ) : r • M = (r : ℂ) • M := by
  ext i j
  simp

/-- The best guess for one matrix: the cost is at least `s / (s + t)` times the squared norm. -/
theorem fit_le {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (P Q : Matrix k l ℂ) :
    s / (s + t) * fsq P ≤ fsq (P - Q) + s * (t⁻¹ * fsq Q) := by
  have hst := add_pos hs ht
  have h1 := fsq_nonneg ((t : ℂ) • P - ((s + t : ℝ) : ℂ) • Q)
  rw [fsq_sub, ip_smul_right, ip_comm ((t : ℂ) • P), ip_smul_right, ip_comm Q, fsq_smul, fsq_smul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h1
  rw [fsq_sub, div_mul_eq_mul_div, div_le_iff₀ hst]
  have h2 := mul_nonneg (inv_nonneg.2 ht.le) h1
  have h3 : t⁻¹ * (t ^ 2 * fsq P - 2 * ((s + t) * (t * ip P Q)) + (s + t) ^ 2 * fsq Q)
      = (t⁻¹ * t) * t * fsq P - 2 * (s + t) * (t⁻¹ * t) * ip P Q
        + ((t⁻¹ * t) * (s + t) + s * t⁻¹ * (s + t)) * fsq Q := by ring
  rw [h3, inv_mul_cancel₀ ht.ne'] at h2
  linarith

/-! ### Projections, and the questions -/

variable [DecidableEq m]

/-- `P` is a projection. -/
def IsProj (P : Matrix m m ℂ) : Prop := Pᴴ = P ∧ P * P = P

/-- The theorem of Pythagoras. -/
theorem IsProj.split {P : Matrix m m ℂ} (hP : IsProj P) (M : Matrix k m ℂ) :
    fsq (M * P) + fsq (M * (1 - P)) = fsq M := by
  have h1 : ip M (M * P) = fsq (M * P) := by
    rw [fsq_eq_ip, ip_mul_right, Matrix.mul_assoc, hP.1, hP.2]
  rw [Matrix.mul_sub, Matrix.mul_one, fsq_sub, h1]
  ring

theorem IsProj.compl {P : Matrix m m ℂ} (hP : IsProj P) : IsProj (1 - P) := by
  constructor
  · rw [conjTranspose_sub, conjTranspose_one, hP.1]
  · rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP.2, sub_self, sub_zero]

/-- Projections make nothing longer. -/
theorem IsProj.mul_le {P : Matrix m m ℂ} (hP : IsProj P) (X : Matrix m κ ℂ) : fsq (P * X) ≤ fsq X := by
  have h1 := hP.split Xᴴ
  have h2 : fsq (Xᴴ * P) = fsq (P * X) := by
    rw [← fsq_conjTranspose (P * X), conjTranspose_mul, hP.1]
  rw [h2, fsq_conjTranspose] at h1
  linarith [fsq_nonneg (Xᴴ * (1 - P))]

/-- `P 0 * P 1 * ⋯ * P (i - 1) * (1 - P i)`: the questions before `i` are answered by "plus", the question `i` by
"minus". -/
def ask : ∀ n : ℕ, (Fin n → Matrix m m ℂ) → Fin n → Matrix m m ℂ
  | 0, _ => fun i => i.elim0
  | n + 1, P => Fin.cons (α := fun _ => Matrix m m ℂ) (1 - P 0) fun i => P 0 * ask n (fun j => P j.succ) i

theorem ask_zero {n : ℕ} (P : Fin (n + 1) → Matrix m m ℂ) : ask (n + 1) P 0 = 1 - P 0 := rfl

theorem ask_succ {n : ℕ} (P : Fin (n + 1) → Matrix m m ℂ) (i : Fin n) :
    ask (n + 1) P i.succ = P 0 * ask n (fun j => P j.succ) i := rfl

/-- At most one question is the first that is answered by "minus". -/
theorem sum_ask_le : ∀ (n : ℕ) (P : Fin n → Matrix m m ℂ), (∀ i, IsProj (P i)) → ∀ M : Matrix k m ℂ,
    ∑ i, fsq (M * ask n P i) ≤ fsq M
  | 0, _, _, M => by
    rw [Fin.sum_univ_zero]
    exact fsq_nonneg M
  | n + 1, P, hP, M => by
    rw [Fin.sum_univ_succ, ask_zero]
    have h1 := sum_ask_le n (fun j => P j.succ) (fun j => hP j.succ) (M * P 0)
    have h2 : ∀ i : Fin n, M * ask (n + 1) P i.succ = M * P 0 * ask n (fun j => P j.succ) i := fun i => by
      rw [ask_succ, Matrix.mul_assoc]
    simp only [h2]
    linarith [(hP 0).split M]

theorem ask_mul_le : ∀ (n : ℕ) (P : Fin n → Matrix m m ℂ), (∀ i, IsProj (P i)) → ∀ (i : Fin n) (X : Matrix m κ ℂ),
    fsq (ask n P i * X) ≤ fsq X
  | 0, _, _, i, _ => i.elim0
  | n + 1, P, hP, i, X =>
    Fin.cases (motive := fun i => fsq (ask (n + 1) P i * X) ≤ fsq X)
      (by rw [ask_zero]; exact (hP 0).compl.mul_le X)
      (fun i => by
        rw [ask_succ, Matrix.mul_assoc]
        exact ((hP 0).mul_le _).trans (ask_mul_le n (fun j => P j.succ) (fun j => hP j.succ) i X)) i

/-- If the questions before `b` are nearly answered by "plus", and the question `b` by "minus", then `ask` changes
nearly nothing.  The errors add up. -/
theorem ask_close {r : ℝ} (C : Matrix m κ ℂ) : ∀ (n : ℕ) (P : Fin n → Matrix m m ℂ), (∀ i, IsProj (P i)) →
    ∀ b : Fin n, (∀ α, α < b → len (P α * C - C) ≤ r) → len (P b * C) ≤ r →
      len (ask n P b * C - C) ≤ ((b : ℕ) + 1) * r
  | 0, _, _, b => b.elim0
  | n + 1, P, hP, b =>
    Fin.cases (motive := fun b : Fin (n + 1) => (∀ α, α < b → len (P α * C - C) ≤ r) → len (P b * C) ≤ r →
        len (ask (n + 1) P b * C - C) ≤ ((b : ℕ) + 1) * r)
      (fun _ h2 => by
        have e : ask (n + 1) P 0 * C - C = -(P 0 * C) := by
          rw [ask_zero, Matrix.sub_mul, Matrix.one_mul]
          abel
        have h0 : (((0 : Fin (n + 1)) : ℕ) : ℝ) = 0 := by simp
        rw [e, len_neg, h0, zero_add, one_mul]
        exact h2)
      (fun i h1 h2 => by
        have h3 := ask_close C n (fun j => P j.succ) (fun j => hP j.succ) i
          (fun α hα => h1 α.succ (Fin.succ_lt_succ_iff.2 hα)) h2
        have h4 := h1 0 (Fin.succ_pos i)
        have e : ask (n + 1) P i.succ * C - C
            = P 0 * (ask n (fun j => P j.succ) i * C - C) + (P 0 * C - C) := by
          rw [ask_succ, Matrix.mul_sub, Matrix.mul_assoc]
          abel
        have h5 : len (P 0 * (ask n (fun j => P j.succ) i * C - C)) ≤ len (ask n (fun j => P j.succ) i * C - C) :=
          Real.sqrt_le_sqrt ((hP 0).mul_le _)
        have h6 : ((i.succ : ℕ) : ℝ) = (i : ℕ) + 1 := by rw [Fin.val_succ, Nat.cast_add, Nat.cast_one]
        rw [e, h6]
        refine (len_add_le _ _).trans ?_
        linarith) b

end general

variable {d : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] {v : ι → Mat d} {a : ι → ℝ}

/-! ### Lists -/

theorem len_col (X : κ → Mat d) : len (colMat X) = √(d : ℝ) * lnorm X := by
  rw [len, fsq_col, sum_fsq_eq, ← lnorm_sq, Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (lnorm_nonneg X)]

theorem lnorm_le_of_len {X : κ → Mat d} {r : ℝ} (hr : 0 ≤ r) (h : len (colMat X) ≤ r * √(d : ℝ)) : lnorm X ≤ r := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have h1 : lnorm X = 0 := by simp [lnorm, lsq, msq]
    rw [h1]
    exact hr
  · have h0 : 0 < √(d : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hd)
    rw [len_col, mul_comm (√(d : ℝ))] at h
    exact le_of_mul_le_mul_right h h0

theorem lnorm_lavg_le {X : κ → ι → Mat d} {r : ℝ} (hr : 0 ≤ r) (h : ∀ k, lnorm (X k) ≤ r) : lnorm (lavg X) ≤ r := by
  have h1 := lnorm_lavg_sub_le (X := X) (Y := fun _ => 0) hr fun k => by
    show lnorm (X k - 0) ≤ r
    rw [sub_zero]
    exact h k
  have h2 : lavg (fun _ : κ => (0 : ι → Mat d)) = 0 := smul_zero _
  rwa [h2, sub_zero] at h1

/-- The score is Lipschitz in the list: `|m(D) - m(E)| ≤ 2 |D - E|` for lists of norm at most `1`. -/
theorem sc_lip' (hv : IsOrth v a) {D E : κ → Mat d} (hD : lnorm D ≤ 1) (hE : lnorm E ≤ 1) :
    sc v a (cov D) ≤ sc v a (cov E) + 2 * d * lnorm (D - E) := by
  have key : ∀ {Z : κ → Mat d}, lnorm Z ≤ 1 → fsq (colMat Z) ≤ d := fun {Z} hZ => by
    rw [fsq_col, sum_fsq_eq, ← lnorm_sq]
    exact mul_le_of_le_one_right (Nat.cast_nonneg d) (pow_le_one₀ (lnorm_nonneg Z) hZ)
  have h1 := score_lip (R := fun i => Rm (v i)) (a := a) (sum_Rm_conj_mul hv.right) hv.pos
    (n := (d : ℝ)) (D := colMat D) (E := colMat E) (key hD) (key hE)
  have h2 : √(fsq (colMat D - colMat E)) = √(d : ℝ) * lnorm (D - E) := len_col (D - E)
  have h3 : 2 * √(d : ℝ) * (√(d : ℝ) * lnorm (D - E)) = 2 * d * lnorm (D - E) := by
    calc 2 * √(d : ℝ) * (√(d : ℝ) * lnorm (D - E)) = 2 * (√(d : ℝ) * √(d : ℝ)) * lnorm (D - E) := by ring
      _ = 2 * d * lnorm (D - E) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) d)]
  rw [h2, h3, ← cov_eq, ← cov_eq] at h1
  exact h1

/-- Finely cut parts are expensive.  For each `h`, the part `s h` of `Z` is finely cut, compared with the
piece `v h`; the rows of `M` are matrices `m`. -/
theorem finely_cut_le (Z : κ → Mat d) (s : ι → Finset κ) {t : ℝ} (ht : 0 < t)
    (h : ∀ h, ∀ M : Matrix (Vx d) (Vx d) ℂ, ∑ q ∈ s h, fsq (M * vecM (Z q)) ≤ t * a h * fsq M) :
    1 / (1 + t) * ∑ h, ∑ q ∈ s h, fsq (Z q * v h) ≤ sc v a (cov Z) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  show _ ≤ rcost (Rm (v i)) (cov Z) (a i) (rfit (Rm (v i)) (cov Z) (a i))
  generalize rfit (Rm (v i)) (cov Z) (a i) = B
  -- the rule `B` is not small, because it has to be large on a finely cut part
  have h1 : t⁻¹ * ∑ q ∈ s i, fsq (B * vecM (Z q)) ≤ a i * fsq B := by
    have h2 := mul_le_mul_of_nonneg_left (h i B) (inv_nonneg.2 ht.le)
    rwa [mul_assoc t, inv_mul_cancel_left₀ ht.ne'] at h2
  -- we leave out the members that are not in the part
  have h3 : ∑ q ∈ s i, fsq ((Rm (v i) - B) * vecM (Z q)) ≤ ∑ q, fsq ((Rm (v i) - B) * vecM (Z q)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ => fsq_nonneg _
  have h4 : ∀ q, 1 / (1 + t) * fsq (Z q * v i)
      ≤ fsq ((Rm (v i) - B) * vecM (Z q)) + 1 * (t⁻¹ * fsq (B * vecM (Z q))) := fun q => by
    have e : (Rm (v i) - B) * vecM (Z q) = vecM (Z q * v i) - B * vecM (Z q) := by
      rw [Matrix.sub_mul, Rm_mul_vecM]
    rw [e, ← fsq_vecM (Z q * v i)]
    exact fit_le one_pos ht _ _
  have h5 := Finset.sum_le_sum fun q (_ : q ∈ s i) => h4 q
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at h5
  simp only [one_mul] at h5
  rw [← Finset.mul_sum] at h5
  rw [rcost, ← fsq_mul_col, fsq_mul_split]
  linarith

/-- The products of a part of a list with the pieces depend on the list with Lipschitz constant `2`. -/
theorem weight_sub_le (hv : IsOrth v a) (s : ι → Finset κ) {X : κ → Mat d} (X' : κ → Mat d) (hX : lnorm X ≤ 1) :
    ∑ h, ∑ q ∈ s h, fsq (X q * v h) ≤ ∑ h, ∑ q ∈ s h, fsq (X' q * v h) + 2 * d * lnorm (X - X') := by
  have h1 : ∀ h q, fsq (X q * v h)
      ≤ fsq (X' q * v h) + 2 * (√(fsq (X q * v h)) * √(fsq ((X - X') q * v h))) := fun h q => by
    have e : X' q * v h = X q * v h - (X - X') q * v h := by
      rw [Pi.sub_apply, Matrix.sub_mul, sub_sub_cancel]
    rw [e, fsq_sub]
    linarith [ip_le (X q * v h) ((X - X') q * v h), fsq_nonneg ((X - X') q * v h)]
  have h2 : ∀ Y : κ → Mat d, ∑ p : ι × κ, fsq (Y p.2 * v p.1) = d * lnorm Y ^ 2 := fun Y => by
    rw [Fintype.sum_prod_type, Finset.sum_comm, lnorm_sq, ← sum_fsq_eq]
    exact Finset.sum_congr rfl fun q _ => sum_fsq_list_mul hv.right (Y q)
  have h3 : ∑ h, ∑ q, √(fsq (X q * v h)) * √(fsq ((X - X') q * v h)) ≤ d * lnorm (X - X') := by
    have h4 : ∑ p : ι × κ, √(fsq (X p.2 * v p.1)) * √(fsq ((X - X') p.2 * v p.1))
        ≤ √(∑ p : ι × κ, fsq (X p.2 * v p.1)) * √(∑ p : ι × κ, fsq ((X - X') p.2 * v p.1)) :=
      Real.sum_sqrt_mul_sqrt_le Finset.univ (fun p => fsq_nonneg _) fun p => fsq_nonneg _
    rw [h2 X, h2 (X - X'), Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (lnorm_nonneg _),
      Real.sqrt_sq (lnorm_nonneg _), mul_mul_mul_comm, Real.mul_self_sqrt (Nat.cast_nonneg d),
      Fintype.sum_prod_type] at h4
    refine h4.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d))
    exact mul_le_of_le_one_left (lnorm_nonneg _) hX
  have h5 : ∑ h, ∑ q ∈ s h, √(fsq (X q * v h)) * √(fsq ((X - X') q * v h))
      ≤ ∑ h, ∑ q, √(fsq (X q * v h)) * √(fsq ((X - X') q * v h)) :=
    Finset.sum_le_sum fun h _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ =>
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h6 := Finset.sum_le_sum fun h (_ : h ∈ Finset.univ) => Finset.sum_le_sum fun q (_ : q ∈ s h) => h1 h q
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h6
  linarith

/-! ### Conjugation by a check -/

/-- `m ↦ w * m * wᴴ` as one matrix. -/
def cj (w : UMat d) : Matrix (Vx d) (Vx d) ℂ := Rm (w : Mat d)ᴴ * Lm (w : Mat d)

theorem cj_col (w : UMat d) (X : κ → Mat d) : cj w * colMat X = colMat (lconj w X) := by
  rw [cj, Matrix.mul_assoc, Lm_mul_col, Rm_mul_col]
  rfl

theorem cj_iso (w : UMat d) : (cj w)ᴴ * cj w = 1 := by
  have h1 : (Rm (w : Mat d)ᴴ)ᴴ * Rm (w : Mat d)ᴴ = 1 := by
    rw [Rm_conj, conjTranspose_conjTranspose, ← Rm_mul, coe_conjTranspose_mul, Rm_one]
  have h2 : (Lm (w : Mat d))ᴴ * Lm (w : Mat d) = 1 := by
    rw [Lm_conj, ← Lm_mul, coe_conjTranspose_mul, Lm_one]
  calc (cj w)ᴴ * cj w = (Lm (w : Mat d))ᴴ * ((Rm (w : Mat d)ᴴ)ᴴ * Rm (w : Mat d)ᴴ) * Lm (w : Mat d) := by
        rw [cj, conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h1, Matrix.mul_one, h2]

theorem cj_herm {w : UMat d} (hw : (w : Mat d)ᴴ = (w : Mat d)) : (cj w)ᴴ = cj w := by
  rw [cj, hw, conjTranspose_mul, Rm_conj, Lm_conj, hw, Lm_Rm_comm]

theorem cj_sq {w : UMat d} (hw : (w : Mat d)ᴴ = (w : Mat d)) : cj w * cj w = 1 := by
  have h := cj_iso w
  rwa [cj_herm hw] at h

/-- How far `w` moves a list depends on its covariance only. -/
theorem lnorm_lconj_sub_congr {Y : κ → Mat d} (h : cov v = cov Y) (w : UMat d) :
    lnorm (lconj w v - v) = lnorm (lconj w Y - Y) := by
  have e1 : (cj w - 1) * colMat v = colMat (lconj w v - v) := by
    rw [Matrix.sub_mul, Matrix.one_mul, cj_col]
    rfl
  have e2 : (cj w - 1) * colMat Y = colMat (lconj w Y - Y) := by
    rw [Matrix.sub_mul, Matrix.one_mul, cj_col]
    rfl
  rw [lnorm, lnorm, lsq_eq_fsq, lsq_eq_fsq, ← fsq_col, ← fsq_col, ← e1, ← e2, fsq_mul_col_congr _ h]

/-- `m ↦ (m + w m w) / 2`, the projection onto the matrices that `w` leaves alone. -/
def keep (w : UMat d) : Matrix (Vx d) (Vx d) ℂ := ((1 / 2 : ℝ) : ℂ) • (1 + cj w)

theorem isProj_keep {w : UMat d} (hw : (w : Mat d)ᴴ = (w : Mat d)) : IsProj (keep w) := by
  constructor
  · rw [keep, conjTranspose_smul, conjTranspose_add, conjTranspose_one, cj_herm hw, Complex.star_def,
      Complex.conj_ofReal]
  · have e : (1 + cj w) * (1 + cj w) = (2 : ℂ) • (1 + cj w) := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, cj_sq hw, two_smul]
      abel
    have h : ((1 / 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) * 2 = ((1 / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [keep, Matrix.smul_mul, Matrix.mul_smul, smul_smul, e, smul_smul, h]

theorem keep_sub (w : UMat d) (X : κ → Mat d) :
    keep w * colMat X - colMat X = ((1 / 2 : ℝ) : ℂ) • colMat (lconj w X - X) := by
  have e : colMat (lconj w X - X) = colMat (lconj w X) - colMat X := rfl
  rw [keep, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, cj_col, e]
  ext p i
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  push_cast
  ring

theorem keep_col (w : UMat d) (X : κ → Mat d) :
    keep w * colMat X = ((1 / 2 : ℝ) : ℂ) • colMat (lconj w X + X) := by
  have e : colMat (lconj w X + X) = colMat (lconj w X) + colMat X := rfl
  rw [keep, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, cj_col, e, add_comm (colMat X)]

/-! ### The list with the errors removed -/

/-- The matrix `T` applied to all members of a list. -/
def app (T : Matrix (Vx d) (Vx d) ℂ) (X : κ → Mat d) : κ → Mat d := fun i => Matrix.of fun x y => (T * colMat X) (x, y) i

theorem colMat_app (T : Matrix (Vx d) (Vx d) ℂ) (X : κ → Mat d) : colMat (app T X) = T * colMat X := rfl

theorem vecM_app (T : Matrix (Vx d) (Vx d) ℂ) (X : κ → Mat d) (i : κ) : vecM (app T X i) = T * vecM (X i) := rfl

variable {N : ℕ}

theorem lavg_apply (X : Fin N → κ → Mat d) (e : Fin N) (q : κ) :
    lavg X (e, q) = (((√(Fintype.card (Fin N) : ℝ))⁻¹ : ℝ) : ℂ) • X e q :=
  rsmul_eq ((√(Fintype.card (Fin N) : ℝ))⁻¹) (X e q)

theorem fsq_lavg_mul (X : Fin N → κ → Mat d) (e : Fin N) (q : κ) (B : Mat d) :
    fsq (lavg X (e, q) * B) = (N : ℝ)⁻¹ * fsq (X e q * B) := by
  rw [lavg_apply, Matrix.smul_mul, fsq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_sqrt_card_sq,
    Fintype.card_fin]

theorem fsq_mul_lavg (M : Matrix (Vx d) (Vx d) ℂ) (X : Fin N → κ → Mat d) (e : Fin N) (q : κ) :
    fsq (M * vecM (lavg X (e, q))) = (N : ℝ)⁻¹ * fsq (M * vecM (X e q)) := by
  have h : vecM (lavg X (e, q)) = (((√(Fintype.card (Fin N) : ℝ))⁻¹ : ℝ) : ℂ) • vecM (X e q) := by
    rw [lavg_apply]
    rfl
  rw [h, Matrix.mul_smul, fsq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_sqrt_card_sq, Fintype.card_fin]

/-- The list `H'`, in which the switches are told apart without errors: the member `y x_β p` of `YYYQYYY` is replaced by
`P_1 ⋯ P_{β-1} (1 - P_β) (y x_β p)`. -/
def cutList (v : ι → Mat d) (x w : Fin N → UMat d) : Fin N × (((ι × ι) × ι) × ((ι × ι) × ι)) → Mat d :=
  lavg fun e => app (ask N (fun α => keep (w α)) e) (around1 (x e : Mat d) v)

/-- The products `y x p`, with `p` in a good row that ends with `h`. -/
def rows (N : ℕ) (a : ι → ℝ) (h : ι) : Finset (Fin N × (((ι × ι) × ι) × ((ι × ι) × ι))) :=
  Finset.univ ×ˢ (Finset.univ ×ˢ low a h)

theorem coe_conj {w : UMat d} (hw : (w : Mat d)ᴴ = (w : Mat d)) (x : UMat d) :
    ((w * x * w⁻¹ : UMat d) : Mat d) = (w : Mat d) * (x : Mat d) * (w : Mat d) := by
  show (w : Mat d) * (x : Mat d) * (w : Mat d)ᴴ = _
  rw [hw]

theorem mnorm_conj_add {w : UMat d} (hw : (w : Mat d)ᴴ = (w : Mat d)) (x : Mat d) :
    mnorm ((w : Mat d) * x * (w : Mat d) + x) = mnorm ((w : Mat d) * x + x * (w : Mat d)) := by
  have h := coe_mul_conjTranspose w
  rw [hw] at h
  have e : (w : Mat d) * x * (w : Mat d) + x = ((w : Mat d) * x + x * (w : Mat d)) * (w : Mat d) := by
    rw [Matrix.add_mul, Matrix.mul_assoc x, h, Matrix.mul_one]
  rw [e, mnorm_mul_unitary]

theorem mnorm_conj_sub {w : UMat d} (hw : (w : Mat d)ᴴ = (w : Mat d)) (x : Mat d) :
    mnorm ((w : Mat d) * x * (w : Mat d) - x) = mnorm ((w : Mat d) * x - x * (w : Mat d)) := by
  have h := coe_mul_conjTranspose w
  rw [hw] at h
  have e : (w : Mat d) * x * (w : Mat d) - x = ((w : Mat d) * x - x * (w : Mat d)) * (w : Mat d) := by
    rw [Matrix.sub_mul, Matrix.mul_assoc x, h, Matrix.mul_one]
  rw [e, mnorm_mul_unitary]

/-- The new list is close to `H`. -/
theorem hidden_sub_cutList_le (hv : Full v) {x w : Fin N → UMat d} {ε : ℝ} (hε : 0 ≤ ε)
    (hwh : ∀ e, (w e : Mat d)ᴴ = (w e : Mat d)) (hw : ∀ e, lnorm (lconj (w e) v - v) ≤ ε)
    (hself : ∀ e, mnorm ((w e : Mat d) * (x e : Mat d) * (w e : Mat d) + (x e : Mat d)) ≤ ε)
    (hother : ∀ e f, f ≠ e → mnorm ((w e : Mat d) * (x f : Mat d) * (w e : Mat d) - (x f : Mat d)) ≤ ε) :
    lnorm (hidden x v - cutList v x w) ≤ 4 * N * ε := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hd : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  have hr : 0 ≤ 4 * N * ε := mul_nonneg (mul_nonneg zero_le_four hN) hε
  rw [hidden, cutList]
  refine lnorm_lavg_sub_le hr fun e => ?_
  rw [lnorm_sub_rev]
  obtain ⟨L, hL⟩ : ∃ L, L = around1 (x e : Mat d) v := ⟨_, rfl⟩
  rw [← hL]
  -- the checks before `e` hardly move the list
  have h1 : ∀ α, α < e → len (keep (w α) * colMat L - colMat L) ≤ √(d : ℝ) * (7 / 2 * ε) := fun α hα => by
    have h2 : lnorm (lconj (w α) L - L) ≤ 7 * ε := by
      rw [hL, lconj_around1]
      have h3 := around1_close ((w α * x e * (w α)⁻¹ : UMat d) : Mat d) (x e) (hv.lconj (w α)).bdd hv.bdd
      have h4 := hother α e hα.ne'
      rw [← coe_conj (hwh α)] at h4
      linarith [hw α]
    rw [keep_sub, len_half, len_col]
    linarith [mul_le_mul_of_nonneg_left h2 hd]
  -- the check `e` nearly turns it into its negative
  have h5 : len (keep (w e) * colMat L) ≤ √(d : ℝ) * (7 / 2 * ε) := by
    have h2 : lnorm (lconj (w e) L + L) ≤ 7 * ε := by
      have h3 := around1_close (-((w e * x e * (w e)⁻¹ : UMat d) : Mat d)) (x e) (hv.lconj (w e)).bdd hv.bdd
      have h4 := hself e
      have e1 : lconj (w e) L + L
          = -(around1 (-((w e * x e * (w e)⁻¹ : UMat d) : Mat d)) (lconj (w e) v) - around1 (x e : Mat d) v) := by
        rw [hL, lconj_around1, around1_neg]
        abel
      have e2 : -((w e * x e * (w e)⁻¹ : UMat d) : Mat d) - (x e : Mat d)
          = -((w e : Mat d) * (x e : Mat d) * (w e : Mat d) + (x e : Mat d)) := by
        rw [coe_conj (hwh e)]
        abel
      have e3 : mnorm (-((w e : Mat d) * (x e : Mat d) * (w e : Mat d) + (x e : Mat d)))
          = mnorm ((w e : Mat d) * (x e : Mat d) * (w e : Mat d) + (x e : Mat d)) := by
        rw [← zero_sub, mnorm_sub_rev, sub_zero]
      rw [e2, e3] at h3
      rw [e1, lnorm_neg]
      linarith [hw e]
    rw [keep_col, len_half, len_col]
    linarith [mul_le_mul_of_nonneg_left h2 hd]
  -- the errors add up
  have h6 := ask_close (colMat L) N (fun α => keep (w α)) (fun α => isProj_keep (hwh α)) e h1 h5
  refine lnorm_le_of_len hr ?_
  have e3 : colMat (app (ask N (fun α => keep (w α)) e) L - L)
      = ask N (fun α => keep (w α)) e * colMat L - colMat L := rfl
  rw [e3]
  refine h6.trans ?_
  have h7 : ((e : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt e.isLt
  have h8 : 0 ≤ √(d : ℝ) * ε := mul_nonneg hd hε
  have h9 := mul_le_mul_of_nonneg_right h7 h8
  have h10 := mul_nonneg hN h8
  linarith

theorem lnorm_cutList_le (hv : Full v) {x w : Fin N → UMat d} (hwh : ∀ e, (w e : Mat d)ᴴ = (w e : Mat d)) :
    lnorm (cutList v x w) ≤ 1 := by
  rw [cutList]
  refine lnorm_lavg_le zero_le_one fun e => lnorm_le_of_len zero_le_one ?_
  rw [colMat_app]
  have h1 : len (ask N (fun α => keep (w α)) e * colMat (around1 (x e : Mat d) v))
      ≤ len (colMat (around1 (x e : Mat d) v)) :=
    Real.sqrt_le_sqrt (ask_mul_le N _ (fun α => isProj_keep (hwh α)) e _)
  refine h1.trans ?_
  rw [len_col, mul_comm (√(d : ℝ))]
  exact mul_le_mul_of_nonneg_right (full_around1 (x e) hv).bdd.lnorm_le (Real.sqrt_nonneg _)

/-! ### Step 2. The switches cut `N` times finer -/

/-- The good rows of the new list are `N` times finer than the pieces. -/
theorem cutList_fine (hv : IsOrth v a) (x : Fin N → UMat d) {w : Fin N → UMat d}
    (hwh : ∀ e, (w e : Mat d)ᴴ = (w e : Mat d)) (h : ι) (M : Matrix (Vx d) (Vx d) ℂ) :
    ∑ q ∈ rows N a h, fsq (M * vecM (cutList v x w q)) ≤ 3 / N * a h * fsq M := by
  obtain ⟨T, hT⟩ : ∃ T : Fin N → Matrix (Vx d) (Vx d) ℂ, T = ask N fun α => keep (w α) := ⟨_, rfl⟩
  have hN : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg N)
  have hah := (hv.pos h).le
  have h1 : ∀ e y p, fsq (M * vecM (cutList v x w (e, (y, p))))
      = (N : ℝ)⁻¹ * fsq (M * T e * Lm (cube v y * (x e : Mat d)) * vecM (cube v p)) := fun e y p => by
    have h2 : vecM (around1 (x e : Mat d) v (y, p)) = Lm (cube v y * (x e : Mat d)) * vecM (cube v p) :=
      (Lm_mul_vecM _ _).symm
    rw [cutList, fsq_mul_lavg, vecM_app, h2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hT]
  -- fix the switch and the first three factors
  have h3 : ∀ e y, ∑ p ∈ low a h, fsq (M * vecM (cutList v x w (e, (y, p))))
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
  have h6 : ∑ e, fsq (M * T e) ≤ fsq M := by
    rw [hT]
    exact sum_ask_le N _ (fun α => isProj_keep (hwh α)) M
  calc ∑ q ∈ rows N a h, fsq (M * vecM (cutList v x w q))
      = ∑ e, ∑ y, ∑ p ∈ low a h, fsq (M * vecM (cutList v x w (e, (y, p)))) := by
        rw [rows, Finset.sum_product]
        exact Finset.sum_congr rfl fun e _ => Finset.sum_product _ _ _
    _ ≤ ∑ e, ∑ y, (N : ℝ)⁻¹ * (3 * a h * fsq (M * T e * Lm (cube v y))) :=
        Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun y _ => h3 e y
    _ = (N : ℝ)⁻¹ * (3 * a h * ∑ e, fsq (M * T e)) := by
        simp only [h5]
        rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (N : ℝ)⁻¹ * (3 * a h * fsq M) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6 (mul_nonneg zero_le_three hah)) hN
    _ = 3 / N * a h * fsq M := by ring

/-- In `H` itself, the good rows have at least `5/8` of the weight. -/
theorem weight_hidden (hv : IsOrth v a) (hN : 0 < N) (x : Fin N → UMat d) :
    5 / 8 * (d : ℝ) ≤ ∑ h, ∑ q ∈ rows N a h, fsq (hidden x v q * v h) := by
  refine (five_eighths_le hv).trans_eq (Finset.sum_congr rfl fun h _ => ?_)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have h1 : ∀ e y p, fsq (hidden x v (e, (y, p)) * v h)
      = (N : ℝ)⁻¹ * fsq (cube v y * ((x e : Mat d) * (cube v p * v h))) := fun e y p => by
    have h2 : around1 (x e : Mat d) v (y, p) * v h = cube v y * ((x e : Mat d) * (cube v p * v h)) := by
      show cube v y * (x e : Mat d) * cube v p * v h = _
      simp only [Matrix.mul_assoc]
    rw [hidden, fsq_lavg_mul, h2]
  have h3 : ∀ e, ∑ y, ∑ p ∈ low a h, fsq (hidden x v (e, (y, p)) * v h)
      = (N : ℝ)⁻¹ * ∑ p ∈ low a h, fsq (cube v p * v h) := fun e => by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [h1]
    rw [← Finset.mul_sum, sum_fsq_mul_list (full_cube hv.full).1, fsq_iso_mul (coe_conjTranspose_mul (x e))]
  have h4 : ∑ q ∈ rows N a h, fsq (hidden x v q * v h)
      = ∑ e, ∑ y, ∑ p ∈ low a h, fsq (hidden x v (e, (y, p)) * v h) := by
    rw [rows, Finset.sum_product]
    exact Finset.sum_congr rfl fun e _ =>
      Finset.sum_product Finset.univ (low a h) fun q => fsq (hidden x v (e, q) * v h)
  calc ∑ p ∈ low a h, fsq (cube v p * v h)
      = ∑ _e : Fin N, (N : ℝ)⁻¹ * ∑ p ∈ low a h, fsq (cube v p * v h) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel_left₀ hN0]
    _ = ∑ e, ∑ y, ∑ p ∈ low a h, fsq (hidden x v (e, (y, p)) * v h) :=
        Finset.sum_congr rfl fun e _ => (h3 e).symm
    _ = ∑ q ∈ rows N a h, fsq (hidden x v q * v h) := h4.symm

/-! ### The proposition -/

/-- The numbers of the last step. -/
theorem numbers {n t : ℝ} (hn : 0 < n) (ht : 0 ≤ t) : 5 / 8 - 2 / n - t ≤ 1 / (1 + 3 / n) * (5 / 8 - t) := by
  have h1 : 0 < n + 3 := by linarith
  have h2 : 1 / (1 + 3 / n) = 1 - 3 / (n + 3) := by
    have e : 1 + 3 / n = (n + 3) / n := by rw [add_div, div_self hn.ne']
    rw [e, one_div_div, eq_sub_iff_add_eq, ← add_div, div_self h1.ne']
  have h3 : 3 / (n + 3) ≤ 3 / n := div_le_div_of_nonneg_left zero_le_three hn (by linarith)
  have h4 : 0 ≤ 3 / (n + 3) := div_nonneg zero_le_three h1.le
  have h5 : 0 ≤ 1 / n := div_nonneg zero_le_one hn.le
  have h6 : 3 / n = 3 * (1 / n) := by ring
  have h7 : 2 / n = 2 * (1 / n) := by ring
  rw [h2, h7]
  rw [h6] at h3
  nlinarith [mul_nonneg h4 ht]

/-- **Hidden switches are noticed.**  `Y` is a full symmetric list and `v` its list of pieces, with squared norms `a`.
The switches `x e` are unitary, the checks `w e` unitary and Hermitian.  Each check moves `Y` by at most `ε`, commutes up
to `ε` with all other switches, and anticommutes up to `ε` with its own.  Then the list `H(Y) = YYYQYYY` with the hidden
switches is finer than `Y`: its score is at least `5/8 - 2/N - 16 N ε`, times `d`. -/
theorem notice (hN : 0 < N) (hv : IsOrth v a) {Y : κ → Mat d} (hvY : cov v = cov Y) {x w : Fin N → UMat d} {ε : ℝ}
    (hwh : ∀ e, (w e : Mat d)ᴴ = (w e : Mat d)) (hw : ∀ e, lnorm (lconj (w e) Y - Y) ≤ ε)
    (hself : ∀ e, mnorm ((w e : Mat d) * (x e : Mat d) * (w e : Mat d) + (x e : Mat d)) ≤ ε)
    (hother : ∀ e f, f ≠ e → mnorm ((w e : Mat d) * (x f : Mat d) * (w e : Mat d) - (x f : Mat d)) ≤ ε) :
    d * (5 / 8 - 2 / N - 16 * N * ε) ≤ sc v a (cov (hidden x Y)) := by
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hε : 0 ≤ ε := (lnorm_nonneg _).trans (hw ⟨0, hN⟩)
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [← cov_hidden_congr x hvY]
  -- remove the errors
  have h1 := hidden_sub_cutList_le hv.full hε hwh
    (fun e => (lnorm_lconj_sub_congr hvY (w e)).le.trans (hw e)) hself hother
  have hH : lnorm (hidden x v) ≤ 1 := (full_hidden x hv.full).bdd.lnorm_le
  have h2 := sc_lip' hv (lnorm_cutList_le (x := x) hv.full hwh) hH
  rw [lnorm_sub_rev] at h2
  -- finely cut parts are expensive
  have h3 := finely_cut_le (v := v) (cutList v x w) (rows N a) (div_pos three_pos hN0) (cutList_fine hv x hwh)
  have h4 := weight_sub_le hv (rows N a) (cutList v x w) hH
  have h5 := weight_hidden hv hN x
  have h6 := mul_le_mul_of_nonneg_left h1 (mul_nonneg zero_le_two hd)
  have h7 : (d : ℝ) * (5 / 8 - 8 * N * ε) ≤ ∑ h, ∑ q ∈ rows N a h, fsq (cutList v x w q * v h) := by linarith
  have h8 : 0 ≤ 1 / (1 + 3 / (N : ℝ)) := by positivity
  have h9 := mul_le_mul_of_nonneg_left h7 h8
  have h10 := mul_le_mul_of_nonneg_left
    (numbers hN0 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hN0.le) hε)) hd
  linarith

end

end GroupApproximation.TwoTapes.Hotel
