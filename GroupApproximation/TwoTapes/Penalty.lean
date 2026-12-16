import GroupApproximation.TwoTapes.NearFit

/-!
# The penalty sees the order of two switches

`K = H B - B H`. Norms are plain; `e` bounds the squared commutators with the list `v`.

The predictor `F h = ofit v a v a h` nearly commutes with `B` (`sum_fsq_ofit_switch`) and is
nearly blind to the side on which `H` acts (`sum_fsq_ofit_side`). Together these make `K`
nearly vanish on the values of `F`, and `F` is close to `T`.
-/

namespace GroupApproximation.TwoTapes

open Matrix
open scoped ComplexOrder

noncomputable section

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- the commutator of two unitaries -/
def comm (H B : UMat d) : Mat d := (H : Mat d) * (B : Mat d) - (B : Mat d) * (H : Mat d)

/-! ### Sums and norms -/

theorem sum_le_comb {κ : Type*} [Fintype κ] {f g k : κ → ℝ} (p q : ℝ)
    (h : ∀ i, f i ≤ p * g i + q * k i) : ∑ i, f i ≤ p * ∑ i, g i + q * ∑ i, k i := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => h i

theorem fsq_add_three {m k : Type*} [Fintype m] [Fintype k] (A B C : Matrix m k ℂ) :
    fsq (A + B + C) ≤ 3 * fsq A + 3 * fsq B + 3 * fsq C := by
  rw [fsq_add, fsq_add, ip_add_left]
  linarith [two_ip_le A B, two_ip_le A C, two_ip_le B C]

/-- a difference of two isometries at most doubles the norm -/
theorem fsq_sub_mul_le {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k]
    {A B : Matrix m m ℂ} (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) (x : Matrix m k ℂ) :
    fsq ((A - B) * x) ≤ 4 * fsq x := by
  have h1 := fsq_sub_le (A * x) (B * x)
  rw [fsq_iso_mul hA, fsq_iso_mul hB] at h1
  rw [Matrix.sub_mul]
  linarith

theorem fsq_unitary_mul (U : UMat d) {k : Type*} [Fintype k] (x : Matrix (Fin d) k ℂ) :
    fsq ((U : Mat d) * x) = fsq x := fsq_iso_mul (coe_conjTranspose_mul U) x

theorem fsq_mul_unitary (U : UMat d) {k : Type*} [Fintype k] (x : Matrix k (Fin d) ℂ) :
    fsq (x * (U : Mat d)) = fsq x := fsq_mul_coiso (coe_mul_conjTranspose U) x

theorem Lm_iso {z : Mat d} (hz : zᴴ * z = 1) : (Lm z)ᴴ * Lm z = 1 := by
  rw [Lm_conj, ← Lm_mul, hz, Lm_one]

theorem Lm_coiso {z : Mat d} (hz : z * zᴴ = 1) : Lm z * (Lm z)ᴴ = 1 := by
  rw [Lm_conj, ← Lm_mul, hz, Lm_one]

theorem Rm_iso {z : Mat d} (hz : z * zᴴ = 1) : (Rm z)ᴴ * Rm z = 1 := by
  rw [Rm_conj, ← Rm_mul, hz, Rm_one]

/-! ### The commutator is a difference of two unitaries -/

theorem comm_eq_sub (H B : UMat d) :
    comm H B = ((H * B : UMat d) : Mat d) - ((B * H : UMat d) : Mat d) := rfl

theorem conjTranspose_iso (U : UMat d) : ((U : Mat d)ᴴ)ᴴ * (U : Mat d)ᴴ = 1 := by
  rw [conjTranspose_conjTranspose, coe_mul_conjTranspose]

theorem fsq_comm_mul_le (H B : UMat d) {k : Type*} [Fintype k] (x : Matrix (Fin d) k ℂ) :
    fsq (comm H B * x) ≤ 4 * fsq x := by
  rw [comm_eq_sub]
  exact fsq_sub_mul_le (coe_conjTranspose_mul _) (coe_conjTranspose_mul _) x

theorem fsq_comm_conj_mul_le (H B : UMat d) {k : Type*} [Fintype k] (x : Matrix (Fin d) k ℂ) :
    fsq ((comm H B)ᴴ * x) ≤ 4 * fsq x := by
  rw [comm_eq_sub, conjTranspose_sub]
  exact fsq_sub_mul_le (conjTranspose_iso _) (conjTranspose_iso _) x

theorem fsq_mul_comm_le (H B : UMat d) {k : Type*} [Fintype k] (x : Matrix k (Fin d) ℂ) :
    fsq (x * comm H B) ≤ 4 * fsq x := by
  have h1 := fsq_comm_conj_mul_le H B xᴴ
  rwa [← conjTranspose_mul, fsq_conjTranspose, fsq_conjTranspose] at h1

theorem fsq_Lm_comm_mul_le (H B : UMat d) (x : Matrix (Vx d) (Vx d) ℂ) :
    fsq (Lm (comm H B) * x) ≤ 4 * fsq x := by
  rw [comm_eq_sub, Lm_sub]
  exact fsq_sub_mul_le (Lm_iso (coe_conjTranspose_mul _)) (Lm_iso (coe_conjTranspose_mul _)) x

theorem fsq_Lm_comm_conj_mul_le (H B : UMat d) (x : Matrix (Vx d) (Vx d) ℂ) :
    fsq (Lm ((comm H B)ᴴ) * x) ≤ 4 * fsq x := by
  rw [comm_eq_sub, conjTranspose_sub, Lm_sub]
  exact fsq_sub_mul_le (Lm_iso (conjTranspose_iso _)) (Lm_iso (conjTranspose_iso _)) x

/-! ### Commutators with products of moves -/

/-- what nearly commutes with every move nearly commutes with every product of two moves -/
theorem sum_fsq_comm_mul {v : ι → Mat d} {a : ι → ℝ} (hv : IsOrth v a) {C : Mat d} {e : ℝ}
    (hC : ∑ i, fsq (C * v i - v i * C) ≤ e) :
    ∑ l, ∑ j, fsq (C * (v l * v j) - v l * v j * C) ≤ 4 * e := by
  have key : ∀ l j, fsq (C * (v l * v j) - v l * v j * C)
      ≤ 2 * fsq ((C * v l - v l * C) * v j) + 2 * fsq (v l * (C * v j - v j * C)) := by
    intro l j
    have e1 : C * (v l * v j) - v l * v j * C
        = (C * v l - v l * C) * v j + v l * (C * v j - v j * C) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      abel
    rw [e1]
    exact fsq_add_le _ _
  have h1 : ∑ l, ∑ j, fsq ((C * v l - v l * C) * v j) = ∑ l, fsq (C * v l - v l * C) :=
    Finset.sum_congr rfl fun l _ => sum_fsq_list_mul hv.right _
  have h2 : ∑ l, ∑ j, fsq (v l * (C * v j - v j * C)) = ∑ j, fsq (C * v j - v j * C) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => sum_fsq_mul_list hv.left _
  have h3 : ∑ l, ∑ j, fsq (C * (v l * v j) - v l * v j * C)
      ≤ 2 * ∑ l, ∑ j, fsq ((C * v l - v l * C) * v j)
        + 2 * ∑ l, ∑ j, fsq (v l * (C * v j - v j * C)) :=
    sum_le_comb 2 2 fun l => sum_le_comb 2 2 fun j => key l j
  rw [h1, h2] at h3
  linarith

theorem fsq_comm_comm_le (H B : UMat d) (y : Mat d) :
    fsq (comm H B * y - y * comm H B)
      ≤ 8 * fsq ((H : Mat d) * y - y * (H : Mat d))
        + 8 * fsq ((B : Mat d) * y - y * (B : Mat d)) := by
  have e1 : comm H B * y - y * comm H B
      = ((H : Mat d) * ((B : Mat d) * y - y * (B : Mat d))
          + ((H : Mat d) * y - y * (H : Mat d)) * (B : Mat d))
        - ((B : Mat d) * ((H : Mat d) * y - y * (H : Mat d))
          + ((B : Mat d) * y - y * (B : Mat d)) * (H : Mat d)) := by
    rw [comm]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have h1 := fsq_add_le ((H : Mat d) * ((B : Mat d) * y - y * (B : Mat d)))
    (((H : Mat d) * y - y * (H : Mat d)) * (B : Mat d))
  have h2 := fsq_add_le ((B : Mat d) * ((H : Mat d) * y - y * (H : Mat d)))
    (((B : Mat d) * y - y * (B : Mat d)) * (H : Mat d))
  rw [fsq_unitary_mul, fsq_mul_unitary] at h1 h2
  rw [e1]
  refine (fsq_sub_le _ _).trans ?_
  linarith

theorem fsq_sq_comm_le (H B : UMat d) {y : Mat d} (hy : yᴴ = y) :
    fsq ((comm H B)ᴴ * comm H B * y - y * ((comm H B)ᴴ * comm H B))
      ≤ 16 * fsq (comm H B * y - y * comm H B) := by
  have e1 : (comm H B)ᴴ * comm H B * y - y * ((comm H B)ᴴ * comm H B)
      = (comm H B)ᴴ * (comm H B * y - y * comm H B)
        + ((comm H B)ᴴ * y - y * (comm H B)ᴴ) * comm H B := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have e2 : (comm H B)ᴴ * y - y * (comm H B)ᴴ = -(comm H B * y - y * comm H B)ᴴ := by
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hy, neg_sub]
  have e3 : fsq ((comm H B)ᴴ * y - y * (comm H B)ᴴ) = fsq (comm H B * y - y * comm H B) := by
    rw [e2, fsq_neg, fsq_conjTranspose]
  have h1 := fsq_comm_conj_mul_le H B (comm H B * y - y * comm H B)
  have h2 := fsq_mul_comm_le H B ((comm H B)ᴴ * y - y * (comm H B)ᴴ)
  rw [e3] at h2
  rw [e1]
  refine (fsq_add_le _ _).trans ?_
  linarith

theorem comm_bound {v : ι → Mat d} {a : ι → ℝ} (hv : IsOrth v a) (H B : UMat d) {e : ℝ}
    (hH : ∑ i, fsq ((H : Mat d) * v i - v i * (H : Mat d)) ≤ e)
    (hB : ∑ i, fsq ((B : Mat d) * v i - v i * (B : Mat d)) ≤ e) :
    ∑ l, ∑ j, fsq ((comm H B)ᴴ * comm H B * (v l * v j) - v l * v j * ((comm H B)ᴴ * comm H B))
      ≤ 1024 * e := by
  have h1 : ∑ i, fsq ((comm H B)ᴴ * comm H B * v i - v i * ((comm H B)ᴴ * comm H B))
      ≤ 128 * ∑ i, fsq ((H : Mat d) * v i - v i * (H : Mat d))
        + 128 * ∑ i, fsq ((B : Mat d) * v i - v i * (B : Mat d)) :=
    sum_le_comb 128 128 fun i => by
      have h2 := fsq_sq_comm_le H B (hv.herm i)
      have h3 := fsq_comm_comm_le H B (v i)
      linarith
  have h4 := sum_fsq_comm_mul hv (e := 256 * e) (h1.trans (by linarith))
  linarith

/-! ### The predictor of the list itself -/

theorem fsq_col_mul_conj {v : ι → Mat d} {a : ι → ℝ} (hv : IsOrth v a) (Y : ι → Mat d) :
    fsq (colMat Y * (colMat v)ᴴ) = ∑ i, a i * fsq (Y i) := by
  classical
  have key : ∀ (z : ℂ) (r : ℝ), (z * ((r : ℂ) * star z)).re = r * ‖z‖ ^ 2 := by
    intro z r
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have h1 : fsq (colMat Y * (colMat v)ᴴ)
      = ip (colMat Y)ᴴ (diagonal (fun i => (a i : ℂ)) * (colMat Y)ᴴ) := by
    rw [← fsq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, fsq_eq_ip,
      ip_mul_left, ← Matrix.mul_assoc, hv.gram]
  rw [h1, ip_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fsq, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [diagonal_mul, conjTranspose_apply, star_star]
  exact key _ _

section Predictor

variable [DecidableEq ι] {v : ι → Mat d} {a : ι → ℝ}

/-- the predictor nearly commutes with the second switch -/
theorem sum_fsq_ofit_switch (hv : IsOrth v a) {B : UMat d} {T : ι → Matrix (Vx d) (Vx d) ℂ}
    {t : ℝ} (hT : NearFit v a B T t) :
    ∑ h, a h * fsq (Lm (B : Mat d) * ofit v a v a h - ofit v a v a h * Lm (B : Mat d))
      ≤ 24 * t := by
  have key : ∀ l h,
      a h * fsq (Lm (v l)
          * (Lm (B : Mat d) * ofit v a v a h - ofit v a v a h * Lm (B : Mat d)))
        ≤ 2 * (a h * fsq (T h * Lm (v l) - Lm (v l) * ofit v a v a h))
          + 2 * (a h * fsq (T h * Lm (v l * (B : Mat d))
            - Lm (v l * (B : Mat d)) * ofit v a v a h)) := by
    intro l h
    have e1 : Lm (v l) * (Lm (B : Mat d) * ofit v a v a h - ofit v a v a h * Lm (B : Mat d))
        = (T h * Lm (v l) - Lm (v l) * ofit v a v a h) * Lm (B : Mat d)
          - (T h * Lm (v l * (B : Mat d)) - Lm (v l * (B : Mat d)) * ofit v a v a h) := by
      rw [Lm_mul]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      abel
    have h1 := fsq_sub_le ((T h * Lm (v l) - Lm (v l) * ofit v a v a h) * Lm (B : Mat d))
      (T h * Lm (v l * (B : Mat d)) - Lm (v l * (B : Mat d)) * ofit v a v a h)
    rw [fsq_mul_coiso (Lm_coiso (coe_mul_conjTranspose B)), ← e1] at h1
    exact (mul_le_mul_of_nonneg_left h1 (hv.pos h).le).trans_eq (by ring)
  have h2 : ∑ h, a h * fsq (Lm (B : Mat d) * ofit v a v a h - ofit v a v a h * Lm (B : Mat d))
      = ∑ l, ∑ h, a h * fsq (Lm (v l)
          * (Lm (B : Mat d) * ofit v a v a h - ofit v a v a h * Lm (B : Mat d))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← Finset.mul_sum]
    exact congrArg (a h * ·)
      (sum_fsq_mul_left (fun l => Lm (v l)) (sum_Lm_conj_mul hv.left) _).symm
  have h3 : ∑ l, ∑ h, a h * fsq (Lm (v l)
          * (Lm (B : Mat d) * ofit v a v a h - ofit v a v a h * Lm (B : Mat d)))
      ≤ 2 * ∑ l, ∑ h, a h * fsq (T h * Lm (v l) - Lm (v l) * ofit v a v a h)
        + 2 * ∑ l, ∑ h, a h * fsq (T h * Lm (v l * (B : Mat d))
          - Lm (v l * (B : Mat d)) * ofit v a v a h) :=
    sum_le_comb 2 2 fun l => sum_le_comb 2 2 fun h => key l h
  rw [h2]
  linarith [hT.left, hT.leftB]

/-- the predictor hardly sees on which side the first switch acts -/
theorem sum_fsq_ofit_side (hv : IsOrth v a) (H : UMat d) {e : ℝ}
    (hH : ∑ i, fsq ((H : Mat d) * v i - v i * (H : Mat d)) ≤ e) :
    ∑ h, a h * fsq ((Lm (H : Mat d) - Rm (H : Mat d)) * ofit v a v a h) ≤ e := by
  have key : ∀ h, a h * fsq ((Lm (H : Mat d) - Rm (H : Mat d)) * ofit v a v a h)
      ≤ 1 / 4 * ∑ i, fsq ((H : Mat d) * (v i * v h) - v i * v h * (H : Mat d)) := by
    intro h
    have e1 : (Lm (H : Mat d) - Rm (H : Mat d)) * ofit v a v a h
        = colMat (fun i => (((a h + a i)⁻¹ : ℝ) : ℂ)
            • ((H : Mat d) * (v i * v h) - v i * v h * (H : Mat d))) * (colMat v)ᴴ := by
      rw [ofit, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      congr 1
      rw [Matrix.sub_mul, Lm_mul_col, Rm_mul_col]
      ext p i
      simp only [mul_diagonal, Matrix.sub_apply, colMat_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [e1, fsq_col_mul_conj hv, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : 0 < a h + a i := add_pos (hv.pos h) (hv.pos i)
    have h2 : a h * a i * (a h + a i)⁻¹ ^ 2 ≤ 1 / 4 := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos h1 2)]
      nlinarith [sq_nonneg (a h - a i)]
    rw [fsq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h2 (fsq_nonneg _))
    ring
  have h3 := sum_fsq_comm_mul hv hH
  rw [Finset.sum_comm] at h3
  calc ∑ h, a h * fsq ((Lm (H : Mat d) - Rm (H : Mat d)) * ofit v a v a h)
      ≤ ∑ h, 1 / 4 * ∑ i, fsq ((H : Mat d) * (v i * v h) - v i * v h * (H : Mat d)) :=
        Finset.sum_le_sum fun h _ => key h
    _ = 1 / 4 * ∑ h, ∑ i, fsq ((H : Mat d) * (v i * v h) - v i * v h * (H : Mat d)) := by
        rw [Finset.mul_sum]
    _ ≤ e := by linarith

end Predictor

/-! ### The penalty -/

/-- `L_K F = (L_H - R_H) [L_B, F] + (L_H - R_H) F L_B - L_B (L_H - R_H) F` -/
theorem fsq_Lm_comm_le (H B : UMat d) (F : Matrix (Vx d) (Vx d) ℂ) :
    fsq (Lm (comm H B) * F) ≤ 12 * fsq (Lm (B : Mat d) * F - F * Lm (B : Mat d))
      + 6 * fsq ((Lm (H : Mat d) - Rm (H : Mat d)) * F) := by
  have e1 : Lm (B : Mat d) * (Rm (H : Mat d) * F) = Rm (H : Mat d) * (Lm (B : Mat d) * F) := by
    rw [← Matrix.mul_assoc, Lm_Rm_comm, Matrix.mul_assoc]
  have e2 : Lm (comm H B) * F
      = (Lm (H : Mat d) - Rm (H : Mat d)) * (Lm (B : Mat d) * F - F * Lm (B : Mat d))
        + (Lm (H : Mat d) - Rm (H : Mat d)) * F * Lm (B : Mat d)
        + -(Lm (B : Mat d) * ((Lm (H : Mat d) - Rm (H : Mat d)) * F)) := by
    rw [comm, Lm_sub, Lm_mul, Lm_mul]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [e1]
    abel
  have h1 := fsq_sub_mul_le (Lm_iso (coe_conjTranspose_mul H)) (Rm_iso (coe_mul_conjTranspose H))
    (Lm (B : Mat d) * F - F * Lm (B : Mat d))
  rw [e2]
  refine (fsq_add_three _ _ _).trans ?_
  rw [fsq_neg, fsq_iso_mul (Lm_iso (coe_conjTranspose_mul B)),
    fsq_mul_coiso (Lm_coiso (coe_mul_conjTranspose B))]
  linarith

theorem fsq_Lm_sq_le (H B : UMat d) (T F : Matrix (Vx d) (Vx d) ℂ) :
    fsq (Lm ((comm H B)ᴴ * comm H B) * T)
      ≤ 8 * fsq (Lm (comm H B) * F) + 32 * fsq (T - F) := by
  have e1 : Lm ((comm H B)ᴴ * comm H B) * T
      = Lm ((comm H B)ᴴ) * (Lm (comm H B) * F)
        + Lm ((comm H B)ᴴ) * (Lm (comm H B) * (T - F)) := by
    rw [Lm_mul]
    simp only [Matrix.mul_sub, Matrix.mul_assoc]
    abel
  have h1 := fsq_Lm_comm_conj_mul_le H B (Lm (comm H B) * F)
  have h2 := fsq_Lm_comm_conj_mul_le H B (Lm (comm H B) * (T - F))
  have h3 := fsq_Lm_comm_mul_le H B (T - F)
  rw [e1]
  refine (fsq_add_le _ _).trans ?_
  linarith

theorem penalty [DecidableEq ι] {v : ι → Mat d} {a : ι → ℝ} (hv : IsOrth v a) (H B : UMat d)
    {T : ι → Matrix (Vx d) (Vx d) ℂ} {t e : ℝ} (hT : NearFit v a B T t)
    (hH : ∑ i, fsq ((H : Mat d) * v i - v i * (H : Mat d)) ≤ e) :
    ∑ h, a h * fsq (Lm ((comm H B)ᴴ * comm H B) * T h) ≤ 2432 * t + 48 * e := by
  have h1 := sum_fsq_ofit_switch hv hT
  have h2 := sum_fsq_ofit_side hv H hH
  have h3 : ∑ h, a h * fsq (Lm (comm H B) * ofit v a v a h)
      ≤ 12 * ∑ h, a h * fsq (Lm (B : Mat d) * ofit v a v a h - ofit v a v a h * Lm (B : Mat d))
        + 6 * ∑ h, a h * fsq ((Lm (H : Mat d) - Rm (H : Mat d)) * ofit v a v a h) :=
    sum_le_comb 12 6 fun h =>
      (mul_le_mul_of_nonneg_left (fsq_Lm_comm_le H B (ofit v a v a h)) (hv.pos h).le).trans_eq
        (by ring)
  have h4 : ∑ h, a h * fsq (Lm ((comm H B)ᴴ * comm H B) * T h)
      ≤ 8 * ∑ h, a h * fsq (Lm (comm H B) * ofit v a v a h)
        + 32 * ∑ h, a h * fsq (T h - ofit v a v a h) :=
    sum_le_comb 8 32 fun h =>
      (mul_le_mul_of_nonneg_left (fsq_Lm_sq_le H B (T h) (ofit v a v a h))
        (hv.pos h).le).trans_eq (by ring)
  linarith [hT.one]

end

end GroupApproximation.TwoTapes
