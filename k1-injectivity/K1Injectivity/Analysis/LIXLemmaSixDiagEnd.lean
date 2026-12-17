/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.Analysis.LIXLemmaSixDiag

/-! # `hdiag`: the transported homotopy is exactly `diag(u, 1)` -/

@[expose] public section

-- Some types are compared after unfolding their definitions.
set_option backward.isDefEq.respectTransparency.types false

namespace K1Injectivity
namespace LIX

open scoped Matrix ComplexOrder CStarAlgebra

attribute [local instance 100000] K1Injectivity.LIX.instSpectralPartialOrder
                                  K1Injectivity.LIX.instSpectralStarOrderedRing

set_option linter.unusedSectionVars false
-- `simp` below runs under `<;>` over sixteen branches and uses different
-- arguments in different ones; the unusedSimpArgs linter aggregates and
-- reports them as unused, but removing any of them leaves goals open.
set_option linter.unusedSimpArgs false

noncomputable section

/-! ## `genU` is block-diagonal, entrywise -/

theorem genU_apply_two_right {x : Fin 3 → ℂ} (hx : x ∈ STW59.unitVectors (Fin 3))
    (hN : x 2 ≠ -1) (hS : x 2 ≠ 1) (i : Fin 3) : genU x i 2 = e3 i := by
  have h := congrFun₂ (genU_mul_rk1 hx hN hS e3) i 2
  simpa [Matrix.mul_apply, rk1_apply, e3, Fin.sum_univ_three, Pi.single_apply] using h

theorem genU_apply_two_left {x : Fin 3 → ℂ} (hx : x ∈ STW59.unitVectors (Fin 3))
    (hN : x 2 ≠ -1) (hS : x 2 ≠ 1) (j : Fin 3) : genU x 2 j = e3 j := by
  have h := congrFun₂ (rk1_e3_mul_genU hx hN hS) 2 j
  simpa [Matrix.mul_apply, rk1_apply, e3, Fin.sum_univ_three, Pi.single_apply] using h

/-! ## The entries of the homotopy at time zero -/

/-- The top-left `2 × 2` block of `genU` is `genU2`. -/
theorem genU2_apply (x : Fin 3 → ℂ) (a b : Fin 2) :
    genU2 x a b = genU x (Fin.castSucc a) (Fin.castSucc b) := by
  simp only [genU2, incl, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;> norm_num

/-- The composite index map: `finProdFinEquiv` puts block `i` at
`{2i, 2i+1}`, and `finSumFinEquiv.symm` splits `Fin 4` as `Fin 3 ⊕ Fin 1`. -/
theorem symm_finTwoTwo (i a : Fin 2) :
    (@finSumFinEquiv 3 1).symm (finTwoTwo (i, a))
      = if i = 0 then Sum.inl (Fin.castSucc a)
        else if a = 0 then Sum.inl 2 else Sum.inr 0 := by
  fin_cases i <;> fin_cases a <;> rfl

/-! ## The transported unitary, entrywise -/

theorem transported_entry (i j : Fin 2) (w : STW59.baseX 0) (a b : Fin 2) :
    ((unitaryHom diagChain (unitaryHom sectionMatrixSymmHom (paddedUnitary 0)) :
        CStarMat 2 (STW59.StageAlgebra 0)) i j :
        STW59.SectionAlgebra (STW59.baseX 0) (STW59.EIdx 0)) w (Sum.inl a) (Sum.inl b)
      = paddedPath4 0 ((w.1 : ↥STW59.sphereFour) : EuclideanSpace ℝ (Fin 5))
          (finTwoTwo (i, a)) (finTwoTwo (j, b)) := rfl

/-- The entries of `diagOne genUnitary`, read in the same coordinates. -/
theorem diagOne_genUnitary_entry (i j : Fin 2) (w : STW59.baseX 0) (a b : Fin 2) :
    ((diagOne genUnitary : CStarMat 2 (STW59.StageAlgebra 0)) i j :
        STW59.SectionAlgebra (STW59.baseX 0) (STW59.EIdx 0)) w (Sum.inl a) (Sum.inl b)
      = if (i : ℕ) = 0 then
          (if (j : ℕ) = 0 then
            genU2 (equatorEmb ((w.1 : ↥STW59.sphereFour) : EuclideanSpace ℝ (Fin 5))) a b
           else 0)
        else (if (j : ℕ) = 0 then 0 else if a = b then 1 else 0) := by
  rw [coe_diagOne_apply]
  by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0 <;>
    simp [hi, hj, coe_genUnitary, coe_genStage, STW59.blockUnitary_def,
      STW59.coe_stageAlgebra_one, STW59.stageProj, Eproj_zero_eq_one, Matrix.one_apply,
      genMat, apply_ite (fun f : C(STW59.baseX 0, ℂ) => f w)]

/-- **`hdiag`.**  The transported unitary is `diag(u, 1)` on the nose, so the
null-homotopy of `paddedPath` is a null-homotopy of `diagOne genUnitary`. -/
theorem transported_eq_diagOne :
    unitaryHom diagChain (unitaryHom sectionMatrixSymmHom (paddedUnitary 0))
      = diagOne genUnitary := by
  refine Subtype.ext (CStarMatrix.ext fun i j => ?_)
  refine STW59.corner_ext (ContinuousMap.ext fun w => ?_)
  refine Matrix.ext fun a b => ?_
  rcases a with a | a
  swap
  · exact a.elim
  rcases b with b | b
  swap
  · exact b.elim
  have hmem : equatorEmb ((w.1 : ↥STW59.sphereFour) : EuclideanSpace ℝ (Fin 5))
      ∈ STW59.unitVectors (Fin 3) := equatorEmb_mem w.1.2
  have hN : equatorEmb ((w.1 : ↥STW59.sphereFour) : EuclideanSpace ℝ (Fin 5)) 2 ≠ -1 :=
    equatorEmb_ne_neg_one _
  have hS : equatorEmb ((w.1 : ↥STW59.sphereFour) : EuclideanSpace ℝ (Fin 5)) 2 ≠ 1 :=
    equatorEmb_ne_one _
  rw [transported_entry, diagOne_genUnitary_entry, paddedPath4, Matrix.reindex_apply,
    Matrix.submatrix_apply, paddedPath_zero, symm_finTwoTwo, symm_finTwoTwo]
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [genU2_apply, genU_apply_two_left hmem hN hS, genU_apply_two_right hmem hN hS,
      e3, Pi.single_apply]

/-- **The second hypothesis of `lixLimit_hasK1InjWitness`.** -/
theorem hdiag_genUnitary :
    diagOne genUnitary ∈ unitaryComponentOne (CStarMat 2 (STW59.StageAlgebra 0)) := by
  have h := transported_mem
  rwa [transported_eq_diagOne] at h

end

end LIX
end K1Injectivity
