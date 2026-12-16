/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LocallyIndicableNonsofic.Reciprocity

/-!
# Recovering the missing part

`K` is any matrix that at most doubles norms, `C = Kᴴ K`. If `C` nearly kills the penalised
predictor `T` and nearly commutes with the products `v l * v j`, then `K` is small.
-/

@[expose] public section

namespace LocallyIndicableNonsofic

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

theorem fsq_mul_split {k κ : Type*} [Fintype k] [Fintype κ] (M : Matrix k (Vx d) ℂ)
    (X : κ → Mat d) : fsq (M * colMat X) = ∑ i, fsq (M * vecM (X i)) := by
  rw [fsq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fsq]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_unique]
  rfl

theorem fsq_mul_vecM {k κ : Type*} [Fintype k] [Fintype κ] (M : Matrix k (Vx d) ℂ)
    (X : κ → Mat d) (i : κ) : fsq (M * vecM (X i)) = ∑ p, ‖(M * colMat X) p i‖ ^ 2 := by
  rw [fsq]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_unique]
  rfl

/-! ### The coefficients of the exact predictor -/

variable {v : ι → Mat d} {a : ι → ℝ}

/-! ### Sums over pairs -/

theorem sum_four_comm (F : ι → ι → ι → ι → ℝ) :
    ∑ j, ∑ l, ∑ i, ∑ h, F j l i h = ∑ h, ∑ j, ∑ i, ∑ l, F j l i h := by
  calc ∑ j, ∑ l, ∑ i, ∑ h, F j l i h = ∑ j, ∑ l, ∑ h, ∑ i, F j l i h :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => Finset.sum_comm
    _ = ∑ j, ∑ h, ∑ l, ∑ i, F j l i h := Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ h, ∑ j, ∑ l, ∑ i, F j l i h := Finset.sum_comm
    _ = ∑ h, ∑ j, ∑ i, ∑ l, F j l i h :=
        Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm

end

end LocallyIndicableNonsofic
