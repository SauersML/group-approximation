import GroupApproximation.TwoTapes.Reciprocity

/-!
# Recovering the missing part

`K` is any matrix that at most doubles norms, `C = Kᴴ K`. If `C` nearly kills the penalised
predictor `T` and nearly commutes with the products `v l * v j`, then `K` is small.
-/

namespace GroupApproximation.TwoTapes

open Matrix
open scoped ComplexOrder

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- move a right factor across the inner product -/
theorem ip_mul_right {k l h : Type*} [Fintype k] [Fintype l] [Fintype h] (A : Matrix k l ℂ)
    (L : Matrix l h ℂ) (B : Matrix k h ℂ) : ip (A * L) B = ip A (B * Lᴴ) := by
  rw [ip_eq_trace', ip_eq_trace', conjTranspose_mul, Matrix.mul_assoc]

theorem ip_self_mul (U V : Mat d) : ip (U * Uᴴ) (V * Vᴴ) = fsq (Vᴴ * U) := by
  rw [ip_mul_right, conjTranspose_conjTranspose, fsq_eq_ip, ip_mul_left,
    conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Bessel's inequality for orthogonal columns with squared norms `a` -/
theorem bessel {k h : Type*} [Fintype k] [Fintype h] {V : Matrix h ι ℂ} {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hV : Vᴴ * V = diagonal fun i => (a i : ℂ)) (M : Matrix k h ℂ) :
    ∑ l, (a l)⁻¹ * ∑ p, ‖(M * V) p l‖ ^ 2 ≤ fsq M := by
  set D : Matrix ι ι ℂ := diagonal fun i => (((a i)⁻¹ : ℝ) : ℂ) with hD
  set P := M * V with hP
  have hDV : D * (Vᴴ * V) = 1 := by
    rw [hV, hD, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (ha i).ne', Complex.ofReal_one]
  have h1 : ip (P * D * Vᴴ) M = ip (P * D) P := by
    rw [ip_mul_right, conjTranspose_conjTranspose, ← hP]
  have h2 : ip (P * D * Vᴴ) (P * D * Vᴴ) = ip (P * D) P := by
    rw [ip_mul_right, conjTranspose_conjTranspose, Matrix.mul_assoc (P * D), Matrix.mul_assoc P,
      hDV, Matrix.mul_one]
  have h3 : ip (P * D) P = ∑ l, (a l)⁻¹ * ∑ p, ‖P p l‖ ^ 2 := by
    rw [ip_eq_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hD, mul_diagonal, Complex.sq_norm, Complex.normSq_apply]
    generalize (a l)⁻¹ = c
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have h4 := fsq_nonneg (P * D * Vᴴ - M)
  rw [fsq_sub, fsq_eq_ip (P * D * Vᴴ), h1, h2, h3] at h4
  linarith

/-- one matrix as a single column -/
def vecM (x : Mat d) : Matrix (Vx d) Unit ℂ := colMat fun _ => x

theorem Lm_mul_vecM (z x : Mat d) : Lm z * vecM x = vecM (z * x) := Lm_mul_col _ _

theorem fsq_vecM (x : Mat d) : fsq (vecM x) = fsq x := by
  rw [vecM, fsq_col]; simp

theorem vecM_sub (x y : Mat d) : vecM (x - y) = vecM x - vecM y := rfl

theorem fsq_mul_split {k κ : Type*} [Fintype k] [Fintype κ] (M : Matrix k (Vx d) ℂ)
    (X : κ → Mat d) : fsq (M * colMat X) = ∑ i, fsq (M * vecM (X i)) := by
  rw [fsq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fsq]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_unique]
  rfl

theorem fsq_Lm_mul_le {K : Mat d} (hK : ∀ x : Mat d, fsq (K * x) ≤ 4 * fsq x)
    (M : Matrix (Vx d) Unit ℂ) : fsq (Lm K * M) ≤ 4 * fsq M := by
  have e : M = vecM (Matrix.of fun a b => M (a, b) ()) := by
    ext p u; rfl
  rw [e, Lm_mul_vecM, fsq_vecM, fsq_vecM]
  exact hK _

theorem fsq_mul_vecM {k κ : Type*} [Fintype k] [Fintype κ] (M : Matrix k (Vx d) ℂ)
    (X : κ → Mat d) (i : κ) : fsq (M * vecM (X i)) = ∑ p, ‖(M * colMat X) p i‖ ^ 2 := by
  rw [fsq]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_unique]
  rfl

theorem fsq_ofReal_smul (c : ℝ) (x : Mat d) : fsq ((c : ℂ) • x) = c ^ 2 * fsq x := by
  rw [fsq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-! ### The coefficients of the exact predictor -/

/-- the coefficient of `v i * v h` in the exact predictor -/
def coef (a : ι → ℝ) (i h : ι) : ℝ := a i / (a h + a i)

theorem coef_nonneg {a : ι → ℝ} (ha : ∀ i, 0 < a i) (i h : ι) : 0 ≤ coef a i h :=
  div_nonneg (ha i).le (add_pos (ha h) (ha i)).le

theorem coef_add {a : ι → ℝ} (ha : ∀ i, 0 < a i) (i h : ι) : coef a i h + coef a h i = 1 := by
  have h1 : a h + a i ≠ 0 := (add_pos (ha h) (ha i)).ne'
  simp only [coef]
  rw [add_comm (a i) (a h), ← add_div, add_comm (a i) (a h), div_self h1]

theorem coef_le_one {a : ι → ℝ} (ha : ∀ i, 0 < a i) (i h : ι) : coef a i h ≤ 1 := by
  linarith [coef_add ha i h, coef_nonneg ha h i]

theorem coef_sq_le_one {a : ι → ℝ} (ha : ∀ i, 0 < a i) (i h : ι) : coef a i h ^ 2 ≤ 1 :=
  pow_le_one₀ (coef_nonneg ha i h) (coef_le_one ha i h)

theorem coef_sq_le_inv {a : ι → ℝ} (ha : ∀ i, 0 < a i) (h l : ι) :
    coef a h l ^ 2 ≤ a h / 4 * (a l)⁻¹ := by
  have h1 : 0 < a l + a h := add_pos (ha l) (ha h)
  simp only [coef]
  rw [div_pow, ← div_eq_mul_inv, div_div, div_le_div_iff₀ (pow_pos h1 2) (mul_pos four_pos (ha l))]
  nlinarith [mul_nonneg (ha h).le (sq_nonneg (a l - a h))]

/-- the product `v i * v h` with its coefficient -/
def wprod (v : ι → Mat d) (a : ι → ℝ) (β : ι × ι) : Mat d :=
  ((coef a β.1 β.2 : ℝ) : ℂ) • (v β.1 * v β.2)

variable {v : ι → Mat d} {a : ι → ℝ}

theorem wprod_conj (hv : IsOrth v a) (β : ι × ι) :
    (wprod v a β)ᴴ = ((coef a β.1 β.2 : ℝ) : ℂ) • (v β.2 * v β.1) := by
  rw [wprod, conjTranspose_smul, conjTranspose_mul, hv.herm, hv.herm, Complex.star_def,
    Complex.conj_ofReal]

theorem ofit_mul_vecM (hv : IsOrth v a) (β : ι × ι) :
    ofit v a v a β.2 * vecM (v β.1) = vecM (wprod v a β) := by
  have h1 := ofit_apply v a hv β.2
  ext p u
  have h2 := congrFun (congrFun h1 p) β.1
  rw [Matrix.mul_apply] at h2 ⊢
  exact h2

theorem sum_fsq_mul_pair (hv : IsOrth v a) (x : Mat d) :
    ∑ β : ι × ι, fsq (x * (v β.1 * v β.2)) = fsq x := by
  rw [Fintype.sum_prod_type]
  simp only [← Matrix.mul_assoc, sum_fsq_list_mul hv.right]

/-! ### Sums over pairs -/

theorem sum_pairs_data (T : ι → Matrix (Vx d) (Vx d) ℂ) :
    ∑ α : ι × ι, ∑ β : ι × ι, fsq ((T β.2 * Lm (v α.2 * v α.1)
        - Lm (v α.2 * v α.1) * ofit v a v a β.2) * vecM (v β.1))
      = ∑ l, ∑ j, ∑ h,
        fsq ((T h * Lm (v l * v j) - Lm (v l * v j) * ofit v a v a h) * colMat v) := by
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun h _ => (fsq_mul_split
    (T h * Lm (v l * v j) - Lm (v l * v j) * ofit v a v a h) v).symm

theorem sum_pairs_comm (C : Mat d) :
    ∑ α : ι × ι, fsq (C * (v α.2 * v α.1) - v α.2 * v α.1 * C)
      = ∑ l, ∑ j, fsq (C * (v l * v j) - v l * v j * C) := by
  simp only [Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem sum_four_comm (F : ι → ι → ι → ι → ℝ) :
    ∑ j, ∑ l, ∑ i, ∑ h, F j l i h = ∑ h, ∑ j, ∑ i, ∑ l, F j l i h := by
  calc ∑ j, ∑ l, ∑ i, ∑ h, F j l i h = ∑ j, ∑ l, ∑ h, ∑ i, F j l i h :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => Finset.sum_comm
    _ = ∑ j, ∑ h, ∑ l, ∑ i, F j l i h := Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ h, ∑ j, ∑ l, ∑ i, F j l i h := Finset.sum_comm
    _ = ∑ h, ∑ j, ∑ i, ∑ l, F j l i h :=
        Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm

/-! ### Comparison of `C` on the values of the two predictors -/

theorem fsq_compare (hv : IsOrth v a) {C : Mat d}
    (hC : ∀ M : Matrix (Vx d) Unit ℂ, fsq (Lm C * M) ≤ 16 * fsq M)
    (T : ι → Matrix (Vx d) (Vx d) ℂ) (z : Mat d) (β : ι × ι) :
    fsq (vecM (z * (C * wprod v a β)) - Lm C * T β.2 * vecM (z * v β.1))
      ≤ 32 * fsq ((T β.2 * Lm z - Lm z * ofit v a v a β.2) * vecM (v β.1))
        + 2 * fsq ((C * z - z * C) * (v β.1 * v β.2)) := by
  have e1 : Lm C * T β.2 * vecM (z * v β.1) = Lm C * (T β.2 * Lm z * vecM (v β.1)) := by
    rw [← Lm_mul_vecM]
    simp only [Matrix.mul_assoc]
  have e2 : Lm z * ofit v a v a β.2 * vecM (v β.1) = vecM (z * wprod v a β) := by
    rw [Matrix.mul_assoc, ofit_mul_vecM hv, Lm_mul_vecM]
  have e : vecM (z * (C * wprod v a β)) - Lm C * T β.2 * vecM (z * v β.1)
      = -(Lm C * ((T β.2 * Lm z - Lm z * ofit v a v a β.2) * vecM (v β.1)))
        - vecM ((C * z - z * C) * wprod v a β) := by
    rw [e1, Matrix.sub_mul (T β.2 * Lm z), e2, Matrix.mul_sub, Lm_mul_vecM,
      Matrix.sub_mul (C * z), vecM_sub, Matrix.mul_assoc C, Matrix.mul_assoc z]
    abel
  have h3 : fsq (vecM ((C * z - z * C) * wprod v a β))
      ≤ fsq ((C * z - z * C) * (v β.1 * v β.2)) := by
    rw [fsq_vecM, wprod, Matrix.mul_smul, fsq_ofReal_smul]
    exact mul_le_of_le_one_left (fsq_nonneg _) (coef_sq_le_one hv.pos _ _)
  have h4 := fsq_sub_le (-(Lm C * ((T β.2 * Lm z - Lm z * ofit v a v a β.2) * vecM (v β.1))))
    (vecM ((C * z - z * C) * wprod v a β))
  rw [fsq_neg] at h4
  rw [e]
  linarith [hC ((T β.2 * Lm z - Lm z * ofit v a v a β.2) * vecM (v β.1))]

theorem sum_compare_le (hv : IsOrth v a) {C : Mat d}
    (hC : ∀ M : Matrix (Vx d) Unit ℂ, fsq (Lm C * M) ≤ 16 * fsq M)
    (T : ι → Matrix (Vx d) (Vx d) ℂ) {t r : ℝ}
    (ht : ∑ l, ∑ j, ∑ h,
      fsq ((T h * Lm (v l * v j) - Lm (v l * v j) * ofit v a v a h) * colMat v) ≤ 4 * t)
    (hr : ∑ l, ∑ j, fsq (C * (v l * v j) - v l * v j * C) ≤ r) :
    ∑ α : ι × ι, ∑ β : ι × ι, fsq (vecM (v α.2 * v α.1 * (C * wprod v a β))
      - Lm C * T β.2 * vecM (v α.2 * v α.1 * v β.1)) ≤ 128 * t + 2 * r := by
  have ht' := (sum_pairs_data (v := v) (a := a) T).le.trans ht
  have hr' := (sum_pairs_comm (v := v) C).le.trans hr
  have h1 := Finset.sum_le_sum fun (α : ι × ι) (_ : α ∈ Finset.univ) =>
    Finset.sum_le_sum fun (β : ι × ι) (_ : β ∈ Finset.univ) =>
      fsq_compare hv hC T (v α.2 * v α.1) β
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_fsq_mul_pair hv] at h1
  linarith

/-! ### Bessel's inequality, summed -/

theorem bessel_one (hv : IsOrth v a) (S : Matrix (Vx d) (Vx d) ℂ) (h j i : ι) :
    ∑ l, coef a h l ^ 2 * fsq (S * vecM (v l * v j * v i))
      ≤ a h / 4 * fsq (S * Rm (v i) * Rm (v j)) := by
  have h3 := bessel hv.pos hv.gram (S * Rm (v i) * Rm (v j))
  have e : S * Rm (v i) * Rm (v j) * colMat v = S * colMat fun l => v l * v j * v i := by
    rw [Matrix.mul_assoc, Rm_mul_col, Matrix.mul_assoc, Rm_mul_col]
  rw [e] at h3
  have h4 : ∀ l, fsq (S * vecM (v l * v j * v i))
      = ∑ p, ‖(S * colMat fun l => v l * v j * v i) p l‖ ^ 2 :=
    fun l => fsq_mul_vecM S (fun l => v l * v j * v i) l
  calc ∑ l, coef a h l ^ 2 * fsq (S * vecM (v l * v j * v i))
      ≤ ∑ l, a h / 4 * ((a l)⁻¹ * ∑ p, ‖(S * colMat fun l => v l * v j * v i) p l‖ ^ 2) := by
        refine Finset.sum_le_sum fun l _ => ?_
        calc coef a h l ^ 2 * fsq (S * vecM (v l * v j * v i))
            ≤ a h / 4 * (a l)⁻¹ * fsq (S * vecM (v l * v j * v i)) :=
              mul_le_mul_of_nonneg_right (coef_sq_le_inv hv.pos h l) (fsq_nonneg _)
          _ = _ := by rw [h4 l, mul_assoc]
    _ ≤ a h / 4 * fsq (S * Rm (v i) * Rm (v j)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left h3 (div_nonneg (hv.pos h).le (by norm_num))

theorem bessel_two (hv : IsOrth v a) (S : Matrix (Vx d) (Vx d) ℂ) (h : ι) :
    ∑ j, ∑ i, ∑ l, coef a h l ^ 2 * fsq (S * vecM (v l * v j * v i)) ≤ a h / 4 * fsq S := by
  have hRm : ∑ i, Rm (v i) * (Rm (v i))ᴴ = 1 := by
    simp only [Rm_conj, hv.herm, ← Rm_mul]
    rw [← Rm_sum, hv.sq, Rm_one]
  have h5 : ∀ M : Matrix (Vx d) (Vx d) ℂ, ∑ i, fsq (M * Rm (v i)) = fsq M :=
    fun M => sum_fsq_mul_right (fun i => Rm (v i)) hRm M
  calc ∑ j, ∑ i, ∑ l, coef a h l ^ 2 * fsq (S * vecM (v l * v j * v i))
      ≤ ∑ j, ∑ i, a h / 4 * fsq (S * Rm (v i) * Rm (v j)) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => bessel_one hv S h j i
    _ = a h / 4 * fsq S := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, h5]

theorem sum_bessel_le (hv : IsOrth v a) (S : ι → Matrix (Vx d) (Vx d) ℂ) :
    ∑ α : ι × ι, ∑ β : ι × ι,
        coef a β.2 α.2 ^ 2 * fsq (S β.2 * vecM (v α.2 * v α.1 * v β.1))
      ≤ (∑ h, a h * fsq (S h)) / 4 := by
  have e : ∑ α : ι × ι, ∑ β : ι × ι,
        coef a β.2 α.2 ^ 2 * fsq (S β.2 * vecM (v α.2 * v α.1 * v β.1))
      = ∑ h, ∑ j, ∑ i, ∑ l, coef a h l ^ 2 * fsq (S h * vecM (v l * v j * v i)) := by
    simp only [Fintype.sum_prod_type]
    exact sum_four_comm fun j l i h => coef a h l ^ 2 * fsq (S h * vecM (v l * v j * v i))
  rw [e, Finset.sum_div]
  refine Finset.sum_le_sum fun h _ => (bessel_two hv (S h) h).trans_eq ?_
  ring

/-! ### The quadratic form in the products -/

theorem quad_symm {C : Mat d} (hC : Cᴴ = C) (x y : Mat d) :
    fsq (xᴴ * (C * y)) = fsq (yᴴ * (C * x)) := by
  have e : (xᴴ * (C * y))ᴴ = yᴴ * (C * x) := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hC, Matrix.mul_assoc]
  rw [← e, fsq_conjTranspose]

theorem half_quad_one (hv : IsOrth v a) (C : Mat d) (S : Matrix (Vx d) (Vx d) ℂ)
    (α β : ι × ι) :
    coef a β.2 α.2 ^ 2 * fsq ((wprod v a α)ᴴ * (C * wprod v a β))
      ≤ 2 * (coef a β.2 α.2 ^ 2 * fsq (S * vecM (v α.2 * v α.1 * v β.1)))
        + 2 * fsq (vecM (v α.2 * v α.1 * (C * wprod v a β))
          - S * vecM (v α.2 * v α.1 * v β.1)) := by
  have h2 : fsq ((wprod v a α)ᴴ * (C * wprod v a β))
      ≤ fsq (vecM (v α.2 * v α.1 * (C * wprod v a β))) := by
    rw [wprod_conj hv α, Matrix.smul_mul, fsq_ofReal_smul, fsq_vecM]
    exact mul_le_of_le_one_left (fsq_nonneg _) (coef_sq_le_one hv.pos _ _)
  have h4 := fsq_add_le (vecM (v α.2 * v α.1 * (C * wprod v a β))
    - S * vecM (v α.2 * v α.1 * v β.1)) (S * vecM (v α.2 * v α.1 * v β.1))
  rw [sub_add_cancel] at h4
  have h5 := mul_le_mul_of_nonneg_left (h2.trans h4) (sq_nonneg (coef a β.2 α.2))
  have h6 := mul_le_of_le_one_left (fsq_nonneg (vecM (v α.2 * v α.1 * (C * wprod v a β))
    - S * vecM (v α.2 * v α.1 * v β.1))) (coef_sq_le_one hv.pos β.2 α.2)
  linarith

theorem half_quad_le (hv : IsOrth v a) (C : Mat d) (S : ι → Matrix (Vx d) (Vx d) ℂ) {g e : ℝ}
    (hg : ∑ α : ι × ι, ∑ β : ι × ι,
      coef a β.2 α.2 ^ 2 * fsq (S β.2 * vecM (v α.2 * v α.1 * v β.1)) ≤ g)
    (he : ∑ α : ι × ι, ∑ β : ι × ι, fsq (vecM (v α.2 * v α.1 * (C * wprod v a β))
      - S β.2 * vecM (v α.2 * v α.1 * v β.1)) ≤ e) :
    ∑ α : ι × ι, ∑ β : ι × ι,
      coef a β.2 α.2 ^ 2 * fsq ((wprod v a α)ᴴ * (C * wprod v a β)) ≤ 2 * g + 2 * e := by
  have h1 := Finset.sum_le_sum fun (α : ι × ι) (_ : α ∈ Finset.univ) =>
    Finset.sum_le_sum fun (β : ι × ι) (_ : β ∈ Finset.univ) =>
      half_quad_one hv C (S β.2) α β
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  linarith

/-- the two coefficients of a pair cannot both be small -/
theorem sum_symm_le (ha : ∀ i, 0 < a i) (Q : ι × ι → ι × ι → ℝ) (hQ : ∀ α β, 0 ≤ Q α β)
    (hs : ∀ α β, Q α β = Q β α) {ω : ℝ}
    (h : ∑ α : ι × ι, ∑ β : ι × ι, coef a β.2 α.2 ^ 2 * Q α β ≤ ω) :
    ∑ α, ∑ β, Q α β ≤ 4 * ω := by
  have h' : ∑ α : ι × ι, ∑ β : ι × ι, coef a α.2 β.2 ^ 2 * Q α β ≤ ω := by
    refine le_trans (le_of_eq ?_) h
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => by rw [hs α β]
  have h1 : ∀ α β : ι × ι,
      Q α β ≤ 2 * (coef a β.2 α.2 ^ 2 * Q α β) + 2 * (coef a α.2 β.2 ^ 2 * Q α β) := by
    intro α β
    have h4 : (coef a β.2 α.2 + coef a α.2 β.2) ^ 2 = 1 := by rw [coef_add ha, one_pow]
    have h2 : 1 ≤ 2 * coef a β.2 α.2 ^ 2 + 2 * coef a α.2 β.2 ^ 2 := by
      nlinarith [sq_nonneg (coef a β.2 α.2 - coef a α.2 β.2)]
    calc Q α β = 1 * Q α β := (one_mul _).symm
      _ ≤ (2 * coef a β.2 α.2 ^ 2 + 2 * coef a α.2 β.2 ^ 2) * Q α β :=
          mul_le_mul_of_nonneg_right h2 (hQ α β)
      _ = _ := by ring
  have h3 := Finset.sum_le_sum fun (α : ι × ι) (_ : α ∈ Finset.univ) =>
    Finset.sum_le_sum fun (β : ι × ι) (_ : β ∈ Finset.univ) => h1 α β
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h3
  linarith

/-- Cauchy--Schwarz for the trace of `∑ β, (K * W β) * (K * W β)ᴴ` -/
theorem sum_sq_le_of_quad {κ : Type*} [Fintype κ] {K C : Mat d} (hC : C = Kᴴ * K)
    (W : κ → Mat d) {q : ℝ} (hq : ∑ α, ∑ β, fsq ((W α)ᴴ * (C * W β)) ≤ q) :
    (∑ β, fsq (K * W β)) ^ 2 ≤ d * q := by
  obtain ⟨P, hP⟩ : ∃ P : Mat d, P = ∑ β, K * W β * (K * W β)ᴴ := ⟨_, rfl⟩
  have h1 : (trace P).re = ∑ β, fsq (K * W β) := by
    rw [hP, trace_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun β _ => by rw [← ip_eq_trace', ← fsq_eq_ip]
  have h0 : ∀ A : Mat d, ip A P = ∑ β, ip A (K * W β * (K * W β)ᴴ) := fun A => by
    rw [hP, ip_sum_right]
  have h2 : fsq P = ∑ α, ∑ β, fsq ((W α)ᴴ * (C * W β)) := by
    rw [fsq_eq_ip, h0]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [ip_comm, h0]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [ip_comm, ip_self_mul, hC]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  have h3 := trace_sq_le P
  rw [h1, h2, Fintype.card_fin] at h3
  exact h3.trans (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg d))

/-! ### Putting the two halves of `v i * v h` together -/

theorem pair_eq_add (hv : IsOrth v a) (β : ι × ι) :
    v β.1 * v β.2 = wprod v a β + (wprod v a β.swap)ᴴ := by
  rw [wprod_conj hv, wprod]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [← add_smul, ← Complex.ofReal_add, coef_add hv.pos, Complex.ofReal_one, one_smul]

theorem mul_wprod_swap_conj (hv : IsOrth v a) {C : Mat d} (hC : Cᴴ = C) (β : ι × ι) :
    C * (wprod v a β.swap)ᴴ = (C * wprod v a β.swap)ᴴ
      + ((coef a β.2 β.1 : ℝ) : ℂ) • (C * (v β.1 * v β.2) - v β.1 * v β.2 * C) := by
  rw [conjTranspose_mul, hC, wprod_conj hv]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
  abel

theorem fsq_mul_pair_le (hv : IsOrth v a) {C : Mat d} (hC : Cᴴ = C) (β : ι × ι) :
    fsq (C * (v β.1 * v β.2)) ≤ 2 * fsq (C * wprod v a β) + 4 * fsq (C * wprod v a β.swap)
      + 4 * fsq (C * (v β.1 * v β.2) - v β.1 * v β.2 * C) := by
  have h2 := fsq_add_le (C * wprod v a β.swap)ᴴ
    (((coef a β.2 β.1 : ℝ) : ℂ) • (C * (v β.1 * v β.2) - v β.1 * v β.2 * C))
  rw [← mul_wprod_swap_conj hv hC β, fsq_conjTranspose, fsq_ofReal_smul] at h2
  have h3 := mul_le_of_le_one_left (fsq_nonneg (C * (v β.1 * v β.2) - v β.1 * v β.2 * C))
    (coef_sq_le_one hv.pos β.2 β.1)
  have h4 := fsq_add_le (C * wprod v a β) (C * (wprod v a β.swap)ᴴ)
  rw [← Matrix.mul_add, ← pair_eq_add hv β] at h4
  linarith

theorem fsq_le_of_halves (hv : IsOrth v a) {K C : Mat d}
    (hK' : ∀ x : Mat d, fsq (Kᴴ * x) ≤ 4 * fsq x) (hC : C = Kᴴ * K) (hCh : Cᴴ = C) {r : ℝ}
    (hr : ∑ l, ∑ j, fsq (C * (v l * v j) - v l * v j * C) ≤ r) :
    fsq C ≤ 24 * ∑ β, fsq (K * wprod v a β) + 4 * r := by
  have hCW : ∀ β, fsq (C * wprod v a β) ≤ 4 * fsq (K * wprod v a β) := fun β => by
    rw [hC, Matrix.mul_assoc]
    exact hK' _
  have h1 : ∀ β : ι × ι, fsq (C * (v β.1 * v β.2)) ≤ 8 * fsq (K * wprod v a β)
      + 16 * fsq (K * wprod v a β.swap)
      + 4 * fsq (C * (v β.1 * v β.2) - v β.1 * v β.2 * C) := fun β => by
    linarith [fsq_mul_pair_le hv hCh β, hCW β, hCW β.swap]
  have hsw : ∑ β : ι × ι, fsq (K * wprod v a β.swap) = ∑ β, fsq (K * wprod v a β) :=
    (Equiv.prodComm ι ι).sum_comp fun β => fsq (K * wprod v a β)
  have hr2 : ∑ β : ι × ι, fsq (C * (v β.1 * v β.2) - v β.1 * v β.2 * C) ≤ r := by
    simp only [Fintype.sum_prod_type]
    exact hr
  have h2 := Finset.sum_le_sum fun (β : ι × ι) (_ : β ∈ Finset.univ) => h1 β
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h2
  rw [sum_fsq_mul_pair hv, hsw] at h2
  linarith

/-- a small penalty on the predictor forces `K` to be small -/
theorem recover {v : ι → Mat d} {a : ι → ℝ} (hv : IsOrth v a) {K : Mat d}
    (hK : ∀ x : Mat d, fsq (K * x) ≤ 4 * fsq x) (hK' : ∀ x : Mat d, fsq (Kᴴ * x) ≤ 4 * fsq x)
    {T : ι → Matrix (Vx d) (Vx d) ℂ} {s t r : ℝ}
    (hs : ∑ h, a h * fsq (Lm (Kᴴ * K) * T h) ≤ s)
    (ht : ∑ l, ∑ j, ∑ h,
      fsq ((T h * Lm (v l * v j) - Lm (v l * v j) * ofit v a v a h) * colMat v) ≤ 4 * t)
    (hr : ∑ l, ∑ j, fsq (Kᴴ * K * (v l * v j) - v l * v j * (Kᴴ * K)) ≤ r) :
    fsq K ^ 2 ≤ d * (48 * √(d * (s / 2 + 256 * t + 4 * r)) + 4 * r) := by
  obtain ⟨C, hC⟩ : ∃ C : Mat d, C = Kᴴ * K := ⟨_, rfl⟩
  rw [← hC] at hs hr
  have hCh : Cᴴ = C := by rw [hC, conjTranspose_mul, conjTranspose_conjTranspose]
  have h16 : ∀ M : Matrix (Vx d) Unit ℂ, fsq (Lm C * M) ≤ 16 * fsq M := fun M => by
    rw [hC, Lm_mul, Matrix.mul_assoc]
    linarith [fsq_Lm_mul_le hK' (Lm K * M), fsq_Lm_mul_le hK M]
  have hE := sum_compare_le hv h16 T ht hr
  have hG := (sum_bessel_le hv fun h => Lm C * T h).trans
    (div_le_div_of_nonneg_right hs (by norm_num : (0 : ℝ) ≤ 4))
  have hQ := sum_symm_le hv.pos (fun α β => fsq ((wprod v a α)ᴴ * (C * wprod v a β)))
    (fun _ _ => fsq_nonneg _) (fun α β => quad_symm hCh (wprod v a α) (wprod v a β))
    (half_quad_le hv C (fun h => Lm C * T h) hG hE)
  have hX := sum_sq_le_of_quad hC (wprod v a) hQ
  have hCle := fsq_le_of_halves hv hK' hC hCh hr
  have hXle : ∑ β, fsq (K * wprod v a β) ≤ 2 * √(d * (s / 2 + 256 * t + 4 * r)) := by
    have e : (d : ℝ) * (4 * (2 * (s / 4) + 2 * (128 * t + 2 * r)))
        = 2 ^ 2 * (d * (s / 2 + 256 * t + 4 * r)) := by ring
    rw [e] at hX
    refine (Real.le_sqrt_of_sq_le hX).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hKC : fsq K = (trace C).re := by rw [fsq_eq_ip, ip, hC]
  have h1 := trace_sq_le C
  rw [← hKC, Fintype.card_fin] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d))
  linarith

end

end GroupApproximation.TwoTapes
