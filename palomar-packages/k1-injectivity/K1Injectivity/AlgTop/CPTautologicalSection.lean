/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.AlgTop.ComplexProjectiveBasic

/-! # An explicit section of `(L*)^{⊕d}` over `ℂP^d` with exactly one zero -/

@[expose] public section

noncomputable section

namespace K1Injectivity.AlgTop

open Matrix
open K1Injectivity.STW59

namespace CPn

variable {d : ℕ}

/-! ## 1. The section attached to a coordinate functional -/

/-- The section of the conjugate line bundle `L̄ ≅ L*` over `CP d` attached to the
`i`-th coordinate functional: at the rank-one projection `q` it is `q̄ · eᵢ`, i.e. the
`i`-th row of `q`. -/
def dualTautComponent (i : Fin (d + 1)) (x : CP d) : Fin (d + 1) → ℂ :=
  fun j => entry x i j

@[simp]
theorem dualTautComponent_apply (i : Fin (d + 1)) (x : CP d) (j : Fin (d + 1)) :
    dualTautComponent i x j = entry x i j := rfl

/-- The section of `(L*)^{⊕d}` over `CP d` given by the `d` coordinate functionals
`ℓ₁, …, ℓ_d`.  Its `i`-th block is the `(i+1)`-st row of the projection. -/
def dualTautSection (x : CP d) : Fin d → Fin (d + 1) → ℂ :=
  fun i => dualTautComponent i.succ x

@[simp]
theorem dualTautSection_apply (x : CP d) (i : Fin d) (j : Fin (d + 1)) :
    dualTautSection x i j = entry x i.succ j := rfl

/-! ## 2. The base point, entrywise -/

theorem basePoint_entry_of_row_ne_zero {a : Fin (d + 1)} (ha : a ≠ 0) (b : Fin (d + 1)) :
    entry (basePoint d) a b = 0 := by
  rw [basePoint_entry, baseVec_apply_of_ne ha, zero_mul]

theorem basePoint_entry_of_col_ne_zero {b : Fin (d + 1)} (hb : b ≠ 0) (a : Fin (d + 1)) :
    entry (basePoint d) a b = 0 := by
  rw [basePoint_entry, baseVec_apply_of_ne hb, star_zero, mul_zero]

/-! ## 3. Exactly one zero -/

/-- If every row of a rank-one projection other than the `0`-th vanishes, then so does
every column other than the `0`-th: the matrix is self-adjoint. -/
theorem col_eq_zero_of_rows_eq_zero {x : CP d}
    (h : ∀ a : Fin (d + 1), a ≠ 0 → ∀ b, entry x a b = 0)
    (a b : Fin (d + 1)) (hb : b ≠ 0) : entry x a b = 0 := by
  rw [entry_symm x a b, h b hb a, star_zero]

/-- **Exactly one zero.**  The section `dualTautSection` of `(L*)^{⊕d}` over `ℂP^d`
vanishes at `x` if and only if `x` is the base point `[1 : 0 : ⋯ : 0]`. -/
theorem dualTautSection_eq_zero_iff (x : CP d) :
    (∀ i j, dualTautSection x i j = 0) ↔ x = basePoint d := by
  constructor
  · intro h
    -- Every row other than the `0`-th vanishes.
    have hrow : ∀ a : Fin (d + 1), a ≠ 0 → ∀ b, entry x a b = 0 := by
      intro a ha b
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq_of_ne_zero ha
      simpa using h i b
    -- Hence every entry off the `(0, 0)` slot vanishes.
    have hoff : ∀ a b : Fin (d + 1), ¬ (a = 0 ∧ b = 0) → entry x a b = 0 := by
      intro a b hab
      by_cases ha : a = 0
      · exact col_eq_zero_of_rows_eq_zero hrow a b (fun hb => hab ⟨ha, hb⟩)
      · exact hrow a ha b
    -- The trace condition pins the surviving entry.
    have htr : entry x 0 0 = 1 := by
      have h1 : (x : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ).trace = 1 := trace_coe x
      rw [Matrix.trace] at h1
      simp only [Matrix.diag_apply] at h1
      rw [Finset.sum_eq_single (0 : Fin (d + 1))] at h1
      · exact h1
      · intro b _ hb
        exact hoff b b (fun hcon => hb hcon.1)
      · intro hcon
        exact absurd (Finset.mem_univ (0 : Fin (d + 1))) hcon
    -- Compare with the base point entrywise.
    refine ext (fun a b => ?_)
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · subst ha
        subst hb
        rw [htr, basePoint_entry_zero_zero]
      · rw [hoff a b (fun hcon => hb hcon.2), basePoint_entry_of_col_ne_zero hb a]
    · rw [hoff a b (fun hcon => ha hcon.1), basePoint_entry_of_row_ne_zero ha b]
  · intro h i j
    rw [dualTautSection_apply, h]
    exact basePoint_entry_of_row_ne_zero (Fin.exists_succ_eq.mp ⟨i, rfl⟩) j

/-! ## 6. The column section: the one fixed by the projection itself -/

/-- The section of the tautological line `L` over `CP d` attached to the `i`-th coordinate:
at the rank-one projection `q` it is the `i`-th **column** of `q`. -/
def tautColComponent (i : Fin (d + 1)) (x : CP d) : Fin (d + 1) → ℂ :=
  fun j => entry x j i

@[simp]
theorem tautColComponent_apply (i : Fin (d + 1)) (x : CP d) (j : Fin (d + 1)) :
    tautColComponent i x j = entry x j i := rfl

/-- The section of `L^{⊕d}` over `CP d` given by the `d` coordinates `1, …, d`. -/
def tautColSection (x : CP d) : Fin d → Fin (d + 1) → ℂ :=
  fun i => tautColComponent i.succ x

@[simp]
theorem tautColSection_apply (x : CP d) (i : Fin d) (j : Fin (d + 1)) :
    tautColSection x i j = entry x j i.succ := rfl

/-- The column section is the entrywise conjugate of the row section. -/
theorem tautColSection_eq_star (x : CP d) (i : Fin d) (j : Fin (d + 1)) :
    tautColSection x i j = star (dualTautSection x i j) := by
  rw [tautColSection_apply, dualTautSection_apply, entry_symm x j i.succ]

/-- **Exactly one zero, for the column section.**  Same zero locus as the row section, by
`entry_symm`. -/
theorem tautColSection_eq_zero_iff (x : CP d) :
    (∀ i j, tautColSection x i j = 0) ↔ x = basePoint d := by
  rw [← dualTautSection_eq_zero_iff]
  constructor
  · intro h i j
    have hi : star (dualTautSection x i j) = 0 := by
      rw [← tautColSection_eq_star]
      exact h i j
    simpa using congrArg star hi
  · intro h i j
    rw [tautColSection_eq_star, h i j, star_zero]

end CPn

end K1Injectivity.AlgTop
