import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.BigOperators
import Mathlib.Algebra.Order.Chebyshev

/-!
# Plain squared Frobenius norms

Elementary facts about `fsq` and the real inner product `ip`. Errors are always added in
squared form, so no square roots of errors occur.
-/

namespace GroupApproximation.TwoTapes

open Matrix
open scoped ComplexOrder

noncomputable section

variable {k h l ι : Type*} [Fintype k] [Fintype h] [Fintype l] [Fintype ι]

/-- plain squared Frobenius norm, not normalised -/
def fsq (M : Matrix k h ℂ) : ℝ := ∑ i, ∑ j, ‖M i j‖ ^ 2

/-- real Frobenius inner product -/
def ip (A B : Matrix k h ℂ) : ℝ := (trace (Aᴴ * B)).re

theorem ip_eq_sum (A B : Matrix k h ℂ) : ip A B = ∑ i, ∑ j, (star (A i j) * B i j).re := by
  rw [Finset.sum_comm]
  simp only [ip, trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]

theorem fsq_eq_ip (A : Matrix k h ℂ) : fsq A = ip A A := by
  rw [ip_eq_sum, fsq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re]

theorem fsq_nonneg (A : Matrix k h ℂ) : 0 ≤ fsq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

@[simp] theorem fsq_zero : fsq (0 : Matrix k h ℂ) = 0 := by simp [fsq]

theorem fsq_conjTranspose (A : Matrix k h ℂ) : fsq Aᴴ = fsq A := by
  rw [fsq, fsq, Finset.sum_comm]
  simp only [conjTranspose_apply, norm_star]

theorem ip_comm (A B : Matrix k h ℂ) : ip A B = ip B A := by
  rw [ip_eq_sum, ip_eq_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re]
  ring

theorem ip_add_left (A B C : Matrix k h ℂ) : ip (A + B) C = ip A C + ip B C := by
  simp [ip, conjTranspose_add, Matrix.add_mul, trace_add]

theorem ip_add_right (A B C : Matrix k h ℂ) : ip A (B + C) = ip A B + ip A C := by
  simp [ip, Matrix.mul_add, trace_add]

theorem ip_sub_left (A B C : Matrix k h ℂ) : ip (A - B) C = ip A C - ip B C := by
  simp [ip, conjTranspose_sub, Matrix.sub_mul, trace_sub]

theorem ip_smul_right (c : ℝ) (A B : Matrix k h ℂ) : ip A ((c : ℂ) • B) = c * ip A B := by
  simp [ip, trace_smul]

theorem ip_sum_right (A : Matrix k h ℂ) (B : ι → Matrix k h ℂ) :
    ip A (∑ i, B i) = ∑ i, ip A (B i) := by
  simp only [ip, Matrix.mul_sum, trace_sum, Complex.re_sum]

/-- move a left factor across the inner product -/
theorem ip_mul_left (L : Matrix k l ℂ) (A : Matrix l h ℂ) (B : Matrix k h ℂ) :
    ip (L * A) B = ip A (Lᴴ * B) := by
  rw [ip, ip, conjTranspose_mul, Matrix.mul_assoc]

theorem fsq_add (A B : Matrix k h ℂ) : fsq (A + B) = fsq A + 2 * ip A B + fsq B := by
  rw [fsq_eq_ip, ip_add_left, ip_add_right, ip_add_right, ip_comm B A, ← fsq_eq_ip, ← fsq_eq_ip]
  ring

theorem fsq_neg (A : Matrix k h ℂ) : fsq (-A) = fsq A := by simp [fsq]

theorem fsq_smul (c : ℂ) (A : Matrix k h ℂ) : fsq (c • A) = ‖c‖ ^ 2 * fsq A := by
  simp only [fsq, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

theorem fsq_sub (A B : Matrix k h ℂ) : fsq (A - B) = fsq A - 2 * ip A B + fsq B := by
  have h1 := fsq_add (A - B) B
  rw [sub_add_cancel, ip_sub_left, ← fsq_eq_ip] at h1
  linarith

theorem fsq_sub_comm (A B : Matrix k h ℂ) : fsq (A - B) = fsq (B - A) := by
  rw [← fsq_neg, neg_sub]

theorem two_ip_le (A B : Matrix k h ℂ) : 2 * ip A B ≤ fsq A + fsq B := by
  have h1 := fsq_nonneg (A - B)
  rw [fsq_sub] at h1
  linarith

theorem fsq_add_le (A B : Matrix k h ℂ) : fsq (A + B) ≤ 2 * fsq A + 2 * fsq B := by
  rw [fsq_add]
  linarith [two_ip_le A B]

theorem fsq_sub_le (A B : Matrix k h ℂ) : fsq (A - B) ≤ 2 * fsq A + 2 * fsq B := by
  rw [sub_eq_add_neg, ← fsq_neg B]
  exact fsq_add_le A (-B)

/-- Cauchy--Schwarz -/
theorem ip_le (A B : Matrix k h ℂ) : ip A B ≤ √(fsq A) * √(fsq B) := by
  have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun p : k × h => ‖A p.1 p.2‖) (fun p => ‖B p.1 p.2‖)
  simp only [Fintype.sum_prod_type] at h1
  refine le_trans ?_ h1
  rw [ip_eq_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  refine (Complex.re_le_norm _).trans_eq ?_
  rw [norm_mul, norm_star]

theorem fsq_mul_le (A : Matrix k l ℂ) (B : Matrix l h ℂ) : fsq (A * B) ≤ fsq A * fsq B := by
  have key : ∀ i j, ‖(A * B) i j‖ ^ 2 ≤ (∑ c, ‖A i c‖ ^ 2) * ∑ c, ‖B c j‖ ^ 2 := fun i j => by
    rw [Matrix.mul_apply]
    calc ‖∑ c, A i c * B c j‖ ^ 2 ≤ (∑ c, ‖A i c‖ * ‖B c j‖) ^ 2 := by
          gcongr
          exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun c _ => norm_mul _ _)
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  calc fsq (A * B) ≤ ∑ i, ∑ j, (∑ c, ‖A i c‖ ^ 2) * ∑ c, ‖B c j‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => key i j
    _ = fsq A * fsq B := by
        rw [fsq, fsq, Finset.sum_comm (f := fun i j => ‖B i j‖ ^ 2), Finset.sum_mul_sum]

theorem sum_fsq_mul_left [DecidableEq l] (L : ι → Matrix k l ℂ)
    (hL : ∑ i, (L i)ᴴ * L i = 1) (M : Matrix l h ℂ) : ∑ i, fsq (L i * M) = fsq M := by
  have h1 : ∀ i, fsq (L i * M) = ip M ((L i)ᴴ * L i * M) := fun i => by
    rw [fsq_eq_ip, ip_mul_left, Matrix.mul_assoc]
  simp only [h1]
  rw [← ip_sum_right, ← Matrix.sum_mul, hL, Matrix.one_mul, fsq_eq_ip]

theorem sum_fsq_mul_right [DecidableEq l] (L : ι → Matrix l k ℂ)
    (hL : ∑ i, L i * (L i)ᴴ = 1) (M : Matrix h l ℂ) : ∑ i, fsq (M * L i) = fsq M := by
  have h1 := sum_fsq_mul_left (fun i => (L i)ᴴ) (by simpa using hL) Mᴴ
  simpa only [← conjTranspose_mul, fsq_conjTranspose] using h1

theorem fsq_iso_mul [DecidableEq l] {L : Matrix k l ℂ} (hL : Lᴴ * L = 1) (M : Matrix l h ℂ) :
    fsq (L * M) = fsq M := by
  rw [fsq_eq_ip, ip_mul_left, ← Matrix.mul_assoc, hL, Matrix.one_mul, fsq_eq_ip]

theorem fsq_mul_coiso [DecidableEq l] {L : Matrix l k ℂ} (hL : L * Lᴴ = 1) (M : Matrix h l ℂ) :
    fsq (M * L) = fsq M := by
  rw [← fsq_conjTranspose, conjTranspose_mul, fsq_iso_mul (by simpa using hL), fsq_conjTranspose]

/-- trace Cauchy--Schwarz -/
theorem trace_sq_le {d : Type*} [Fintype d] [DecidableEq d] (x : Matrix d d ℂ) :
    (trace x).re ^ 2 ≤ Fintype.card d * fsq x := by
  have h1 : (trace x).re = ∑ i, (x i i).re := by
    simp only [trace, diag_apply, Complex.re_sum]
  rw [h1]
  calc (∑ i, (x i i).re) ^ 2 ≤ Fintype.card d * ∑ i, (x i i).re ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => (x i i).re)
    _ ≤ Fintype.card d * fsq x := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
        calc (x i i).re ^ 2 ≤ ‖x i i‖ ^ 2 := by
              rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith [mul_self_nonneg (x i i).im]
          _ ≤ ∑ j, ‖x i j‖ ^ 2 :=
              Finset.single_le_sum (f := fun j => ‖x i j‖ ^ 2) (fun j _ => sq_nonneg _)
                (Finset.mem_univ i)

end

end GroupApproximation.TwoTapes
