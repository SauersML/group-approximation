/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.ProjectiveSpaceChart

/-! # The hyperplane `ℂP^d ⊂ ℂP^{d+1}` -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace K1Injectivity.CharClass

open Matrix
open K1Injectivity.STW59

namespace CPn

variable {d : ℕ}

/-! ## 1. The padded matrix -/

/-- The matrix of `x : CP d` padded by a zero row and a zero column. -/
def inclMat (x : CP d) : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ :=
  Matrix.of (Fin.cons (0 : Fin (d + 2) → ℂ)
    fun i => Fin.cons (0 : ℂ) ((x : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) i))

@[simp] theorem inclMat_zero_row (x : CP d) (b : Fin (d + 2)) : inclMat x 0 b = 0 := by
  simp [inclMat]

@[simp] theorem inclMat_succ_zero (x : CP d) (i : Fin (d + 1)) : inclMat x i.succ 0 = 0 := by
  simp [inclMat]

@[simp] theorem inclMat_succ_succ (x : CP d) (i j : Fin (d + 1)) :
    inclMat x i.succ j.succ = entry x i j := by
  simp [inclMat]

@[simp] theorem inclMat_zero_col (x : CP d) (a : Fin (d + 2)) : inclMat x a 0 = 0 := by
  refine Fin.cases ?_ ?_ a <;> simp

theorem inclMat_mem (x : CP d) : inclMat x ∈ cpSet (d + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · refine Matrix.ext fun a b => ?_
    rw [Matrix.conjTranspose_apply]
    refine Fin.cases ?_ ?_ a
    · refine Fin.cases ?_ ?_ b <;> intros <;> simp
    · intro i
      refine Fin.cases ?_ ?_ b
      · simp
      · intro j
        rw [inclMat_succ_succ, inclMat_succ_succ]
        exact (entry_symm x i j).symm
  · refine Matrix.ext fun a b => ?_
    rw [Matrix.mul_apply]
    refine Fin.cases ?_ ?_ a
    · simp
    · intro i
      refine Fin.cases ?_ ?_ b
      · simp
      · intro j
        rw [Fin.sum_univ_succ]
        simp only [inclMat_succ_zero, inclMat_zero_row, zero_mul, inclMat_succ_succ, zero_add]
        exact entry_sum_mul x i j
  · simp only [Matrix.trace, Matrix.diag_apply]
    rw [Fin.sum_univ_succ]
    simp only [inclMat_zero_row, inclMat_succ_succ, zero_add]
    have h := trace_coe x
    simpa only [Matrix.trace, Matrix.diag_apply] using h

/-- **The hyperplane inclusion** `ℂP^d ↪ ℂP^{d+1}`,
`[z₀ : ⋯ : z_d] ↦ [0 : z₀ : ⋯ : z_d]`. -/
def incl (x : CP d) : CP (d + 1) := ⟨inclMat x, inclMat_mem x⟩

@[simp] theorem incl_entry (x : CP d) (a b : Fin (d + 2)) :
    entry (incl x) a b = inclMat x a b := rfl

@[simp] theorem incl_entry_zero_zero (x : CP d) : entry (incl x) 0 0 = 0 := by simp

/-! ## 2. `incl` is a closed embedding -/

theorem continuous_incl : Continuous (incl (d := d)) := by
  apply Continuous.subtype_mk
  refine continuous_matrix fun a b => ?_
  refine Fin.cases ?_ ?_ a
  · simpa only [inclMat_zero_row] using continuous_const
  · intro i
    refine Fin.cases ?_ ?_ b
    · simpa only [inclMat_succ_zero] using continuous_const
    · intro j
      simpa only [inclMat_succ_succ] using continuous_entry (d := d) i j

/-! ## 3. The image is the complement of the affine chart -/

/-- The `(d+1)`-block of a point of `ℂP^{d+1}` whose `(0,0)` entry vanishes. -/
def deincl (y : CP (d + 1)) (hy : entry y 0 0 = 0) : CP d := by
  refine ⟨Matrix.of fun i j => entry y i.succ j.succ, ?_, ?_, ?_⟩
  · refine Matrix.ext fun i j => ?_
    rw [Matrix.conjTranspose_apply]
    simp only [Matrix.of_apply]
    exact (entry_symm y i.succ j.succ).symm
  · refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply]
    have hsplit := entry_sum_mul y i.succ j.succ
    rw [Fin.sum_univ_succ, entry_col_eq_zero y hy i.succ, zero_mul, zero_add] at hsplit
    exact hsplit
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
    have htr := trace_coe y
    simp only [Matrix.trace, Matrix.diag_apply] at htr
    rw [Fin.sum_univ_succ] at htr
    rw [show ((y : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ) 0 0) = entry y 0 0 from rfl, hy,
      zero_add] at htr
    exact htr

@[simp] theorem deincl_entry (y : CP (d + 1)) (hy : entry y 0 0 = 0) (i j : Fin (d + 1)) :
    entry (deincl y hy) i j = entry y i.succ j.succ := rfl

theorem incl_deincl (y : CP (d + 1)) (hy : entry y 0 0 = 0) : incl (deincl y hy) = y := by
  refine ext fun a b => ?_
  refine Fin.cases ?_ ?_ a
  · rw [incl_entry, inclMat_zero_row]
    exact (entry_row_eq_zero y hy b).symm
  · intro i
    refine Fin.cases ?_ ?_ b
    · rw [incl_entry, inclMat_succ_zero]
      exact (entry_col_eq_zero y hy i.succ).symm
    · intro j
      rw [incl_entry, inclMat_succ_succ, deincl_entry]

end CPn

end K1Injectivity.CharClass
