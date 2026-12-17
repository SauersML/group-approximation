/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.Analysis.CStarKOne

/-! # A single unitary refutes `K_1`-injectivity -/

@[expose] public section

namespace K1Injectivity

universe u

noncomputable section

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- `diag (u, 1) ∈ U(M_2(A))`: the image of a unitary `u ∈ U(A)` under the 1×1 matrix
identification followed by the block inclusion `M_1(A) → M_2(A)`. -/
def diagOne (u : unitary A) : unitary (CStarMat 2 A) :=
  blockOneUnitary (by norm_num : (1 : ℕ) ≤ 2) (unitaryOneByOne A u)

omit [PartialOrder A] [StarOrderedRing A] in
theorem coe_diagOne (u : unitary A) :
    ((diagOne u : unitary (CStarMat 2 A)) : CStarMat 2 A)
      = blockOne (toOneByOneHom A (u : A)) 2 := rfl

omit [PartialOrder A] [StarOrderedRing A] in
theorem coe_diagOne_apply (u : unitary A) (i j : Fin 2) :
    ((diagOne u : unitary (CStarMat 2 A)) : CStarMat 2 A) i j =
      if (i : ℕ) = 0 then (if (j : ℕ) = 0 then (u : A) else 0)
      else (if (j : ℕ) = 0 then 0 else 1) := by
  have hi2 : (i : ℕ) < 2 := i.isLt
  have hj2 : (j : ℕ) < 2 := j.isLt
  rw [coe_diagOne]
  by_cases hi : (i : ℕ) = 0
  · have hi' : (i : ℕ) < 1 := by omega
    by_cases hj : (j : ℕ) = 0
    · have hj' : (j : ℕ) < 1 := by omega
      rw [blockOne_apply_of_lt_of_lt _ i j hi' hj', toOneByOneHom_apply, ite_eq_left hi, ite_eq_left hj]
    · have hj' : ¬ ((j : ℕ) < 1) := by omega
      rw [blockOne_apply_of_lt_of_not_lt _ i j hi' hj', ite_eq_left hi, ite_eq_right hj]
  · have hi' : ¬ ((i : ℕ) < 1) := by omega
    by_cases hj : (j : ℕ) = 0
    · have hj' : (j : ℕ) < 1 := by omega
      rw [blockOne_apply_of_not_lt_of_lt _ i j hi' hj', ite_eq_right hi, ite_eq_left hj]
    · have hj' : ¬ ((j : ℕ) < 1) := by omega
      rw [blockOne_apply_of_not_lt_of_not_lt _ i j hi' hj', ite_eq_right hi, ite_eq_right hj,
        ite_eq_left (show i = j from Fin.eq_of_val_eq (by omega))]

end

end K1Injectivity
