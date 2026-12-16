import GroupApproximation.TwoTapes.Frob
import GroupApproximation.TwoTapes.Mix
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Lists as rectangular matrices, multiplications as square ones

A `d` by `d` matrix is a vector indexed by `d × d`. A list is a matrix with one column per entry.
-/

namespace GroupApproximation.TwoTapes

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

variable {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- the index set of vectorised matrices -/
abbrev Vx (d : ℕ) := Fin d × Fin d

/-- left multiplication by `z` -/
def Lm (z : Mat d) : Matrix (Vx d) (Vx d) ℂ := z ⊗ₖ (1 : Mat d)

/-- right multiplication by `v` -/
def Rm (v : Mat d) : Matrix (Vx d) (Vx d) ℂ := (1 : Mat d) ⊗ₖ vᵀ

/-- the matrix whose columns are the entries of the list -/
def colMat (X : ι → Mat d) : Matrix (Vx d) ι ℂ := Matrix.of fun p i => X i p.1 p.2

omit [Fintype ι] in
@[simp] theorem colMat_apply (X : ι → Mat d) (p : Vx d) (i : ι) :
    colMat X p i = X i p.1 p.2 := rfl

omit [Fintype ι] in
theorem Lm_mul_col (z : Mat d) (X : ι → Mat d) :
    Lm z * colMat X = colMat fun i => z * X i := by
  ext p i
  simp [Lm, Matrix.mul_apply, Fintype.sum_prod_type, one_apply, Finset.sum_ite_eq]

omit [Fintype ι] in
theorem Rm_mul_col (v : Mat d) (X : ι → Mat d) :
    Rm v * colMat X = colMat fun i => X i * v := by
  ext p i
  simp [Rm, Matrix.mul_apply, Fintype.sum_prod_type, one_apply, Finset.sum_ite_eq, mul_comm]

theorem Lm_mul (z w : Mat d) : Lm (z * w) = Lm z * Lm w := by
  rw [Lm, Lm, Lm, ← mul_kronecker_mul, Matrix.one_mul]

theorem Rm_mul (v w : Mat d) : Rm (v * w) = Rm w * Rm v := by
  rw [Rm, Rm, Rm, ← mul_kronecker_mul, Matrix.one_mul, transpose_mul]

@[simp] theorem Lm_one : Lm (1 : Mat d) = 1 := one_kronecker_one

@[simp] theorem Rm_one : Rm (1 : Mat d) = 1 := by
  rw [Rm, transpose_one]; exact one_kronecker_one

theorem Lm_conj (z : Mat d) : (Lm z)ᴴ = Lm zᴴ := by
  rw [Lm, Lm, conjTranspose_kronecker, conjTranspose_one]

theorem Rm_conj (v : Mat d) : (Rm v)ᴴ = Rm vᴴ := by
  rw [Rm, Rm, conjTranspose_kronecker, conjTranspose_one]; rfl

theorem Lm_sub (z w : Mat d) : Lm (z - w) = Lm z - Lm w := by
  ext p q; simp [Lm, sub_mul]

theorem Rm_sub (z w : Mat d) : Rm (z - w) = Rm z - Rm w := by
  ext p q; simp [Rm, mul_sub]

theorem Lm_smul (c : ℂ) (z : Mat d) : Lm (c • z) = c • Lm z := by
  ext p q; simp [Lm, mul_assoc]

theorem Rm_smul (c : ℂ) (z : Mat d) : Rm (c • z) = c • Rm z := by
  ext p q; simp [Rm, mul_left_comm]

theorem Lm_sum (z : ι → Mat d) : Lm (∑ i, z i) = ∑ i, Lm (z i) := by
  ext p q; simp [Lm, Matrix.sum_apply, Finset.sum_mul]

theorem Rm_sum (z : ι → Mat d) : Rm (∑ i, z i) = ∑ i, Rm (z i) := by
  ext p q; simp [Rm, Matrix.sum_apply, Finset.mul_sum]

theorem Lm_Rm_comm (z v : Mat d) : Lm z * Rm v = Rm v * Lm z := by
  rw [Lm, Rm, ← mul_kronecker_mul, ← mul_kronecker_mul]; simp

theorem sum_Lm_conj_mul {z : ι → Mat d} (hz : ∑ i, (z i)ᴴ * z i = 1) :
    ∑ i, (Lm (z i))ᴴ * Lm (z i) = 1 := by
  simp only [Lm_conj, ← Lm_mul]
  rw [← Lm_sum, hz, Lm_one]

theorem sum_Lm_mul_conj {z : ι → Mat d} (hz : ∑ i, z i * (z i)ᴴ = 1) :
    ∑ i, Lm (z i) * (Lm (z i))ᴴ = 1 := by
  simp only [Lm_conj, ← Lm_mul]
  rw [← Lm_sum, hz, Lm_one]

theorem sum_Rm_conj_mul {v : ι → Mat d} (hv : ∑ i, v i * (v i)ᴴ = 1) :
    ∑ i, (Rm (v i))ᴴ * Rm (v i) = 1 := by
  simp only [Rm_conj, ← Rm_mul]
  rw [← Rm_sum, hv, Rm_one]

theorem cov_eq (X : ι → Mat d) : cov X = colMat X * (colMat X)ᴴ := by
  ext p q
  simp [cov, Matrix.mul_apply]

theorem fsq_col (X : ι → Mat d) : fsq (colMat X) = ∑ i, fsq (X i) := by
  rw [fsq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fsq, Fintype.sum_prod_type]
  rfl

/-- quadratic expressions in a list depend only on its covariance -/
theorem fsq_mul_col {k : Type*} [Fintype k] (M : Matrix k (Vx d) ℂ) (X : ι → Mat d) :
    fsq (M * colMat X) = (trace (M * cov X * Mᴴ)).re := by
  rw [← fsq_conjTranspose, fsq_eq_ip, ip, conjTranspose_conjTranspose, conjTranspose_mul, cov_eq]
  simp only [Matrix.mul_assoc]

theorem fsq_mul_col_congr {k : Type*} [Fintype k] (M : Matrix k (Vx d) ℂ)
    {X : ι → Mat d} {Y : κ → Mat d} (hXY : cov X = cov Y) :
    fsq (M * colMat X) = fsq (M * colMat Y) := by
  rw [fsq_mul_col, fsq_mul_col, hXY]

theorem sum_fsq_mul_list {z : ι → Mat d} (hz : ∑ i, (z i)ᴴ * z i = 1)
    (x : Mat d) : ∑ i, fsq (z i * x) = fsq x := sum_fsq_mul_left z hz x

theorem sum_fsq_list_mul {z : ι → Mat d} (hz : ∑ i, z i * (z i)ᴴ = 1)
    (x : Mat d) : ∑ i, fsq (x * z i) = fsq x := sum_fsq_mul_right z hz x

theorem fsq_one : fsq (1 : Mat d) = d := by
  simp [fsq, one_apply, apply_ite, Finset.sum_ite_eq]

theorem msq_eq_fsq (x : Mat d) : msq x = fsq x / d := rfl

theorem lsq_eq_fsq (X : ι → Mat d) : lsq X = (∑ i, fsq (X i)) / d := by
  rw [lsq, Finset.sum_div]; rfl

theorem sum_fsq_eq (X : ι → Mat d) : ∑ i, fsq (X i) = d * lsq X := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [fsq]
  · have : (d : ℝ) ≠ 0 := by positivity
    rw [lsq_eq_fsq]; field_simp

theorem fsq_eq_msq (x : Mat d) : fsq x = d * msq x := by
  have := sum_fsq_eq (fun _ : Unit => x)
  simpa [lsq] using this

/-- a full list has plain squared norm `d` -/
theorem Full.sum_fsq {X : ι → Mat d} (hX : Full X) : ∑ i, fsq (X i) = d := by
  have h1 := sum_fsq_mul_list hX.1 1
  simpa only [Matrix.mul_one, fsq_one] using h1

end

end GroupApproximation.TwoTapes
