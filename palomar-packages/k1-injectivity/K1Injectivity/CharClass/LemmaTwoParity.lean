/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LIXSectionManuscript
public import K1Injectivity.CharClass.ParityEven

/-! # Step D, instantiated at the LIX base -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace K1Injectivity.CharClass

open scoped Matrix
open K1Injectivity.STW59
open K1Injectivity.AlgTop.CPn

set_option linter.unusedSectionVars false

variable {ℓ : ℕ}

/-! ## 1. The rank of `V`, explicitly -/

variable {dd : Fin ℓ → ℕ}

theorem trace_Hmat (m : baseM dd) : Matrix.trace (Hmat m) = ((∑ j, dd j : ℕ) : ℂ) := by
  rw [Hmat, Matrix.trace_blockDiagonal']
  have hone : ∀ b : HBlk dd,
      Matrix.trace ((m.2 b.1 : CP (dd b.1)) :
        Matrix (Fin (dd b.1 + 1)) (Fin (dd b.1 + 1)) ℂ) = 1 := fun b => trace_coe (m.2 b.1)
  rw [Finset.sum_congr rfl fun b (_ : b ∈ Finset.univ) => hone b]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  rw [Finset.card_univ, Fintype.card_sigma]
  simp

/-- The trace of a `2 × 2` block matrix with **different** index types on the two
diagonal blocks.  `MappingTorusProjection.trace_fromBlocks'` is the square-blocks version;
`V = 𝟏³ ⊕ H` needs this one. -/
theorem trace_fromBlocks_gen {l m : Type*} [Fintype l] [Fintype m] (A : Matrix l l ℂ)
    (B : Matrix l m ℂ) (C : Matrix m l ℂ) (D : Matrix m m ℂ) :
    Matrix.trace (Matrix.fromBlocks A B C D) = Matrix.trace A + Matrix.trace D := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]

theorem trace_Vmat (m : baseM dd) :
    Matrix.trace (Vmat m) = (((∑ j, dd j : ℕ) + 3 : ℕ) : ℂ) := by
  rw [Vmat, trace_fromBlocks_gen, trace_Hmat, Matrix.trace_one, Fintype.card_fin]
  push_cast
  ring

end K1Injectivity.CharClass
