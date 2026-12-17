/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.Analysis.LIXLemmaSixShape
public import K1Injectivity.Analysis.LIXLimitAlgebra

/-! # The generator keeps its shape all the way up the tower -/

@[expose] public section

-- Some types are compared after unfolding their definitions.
set_option backward.isDefEq.respectTransparency.types false

namespace K1Injectivity
namespace LIX

open scoped Matrix Kronecker ComplexOrder CStarAlgebra

set_option linter.unusedSectionVars false

noncomputable section

/-- Associativity of the block sum under the reindexing `eIdxSucc`, in the
form `STW59.Eproj_succ` uses it: entrywise it is `rfl`. -/
theorem reindex_eIdxSucc_fromBlocks {j : ℕ}
    (P : Matrix (Fin 2) (Fin 2) C(STW59.baseX (j + 1), ℂ))
    (Q : Matrix (STW59.HIdx j) (STW59.HIdx j) C(STW59.baseX (j + 1), ℂ))
    (N : Matrix (STW59.NIdx j) (STW59.NIdx j) C(STW59.baseX (j + 1), ℂ)) :
    Matrix.reindex (STW59.eIdxSucc j) (STW59.eIdxSucc j)
        (Matrix.fromBlocks (Matrix.fromBlocks P 0 0 Q) 0 0 N)
      = Matrix.fromBlocks P 0 0 (Matrix.fromBlocks Q 0 0 N) := by
  ext a b
  rcases a with a | (a | a) <;> rcases b with b | (b | b) <;> rfl

theorem toFunctionMatrix_connect (j : ℕ) (a : STW59.StageAlgebra j) :
    STW59.toFunctionMatrix
        ((STW59.connect j a : STW59.StageAlgebra (j + 1)) :
          STW59.SectionAlgebra (STW59.baseX (j + 1)) (STW59.EIdx (j + 1)))
      = STW59.connectMatrix j
          (STW59.toFunctionMatrix
            (a : STW59.SectionAlgebra (STW59.baseX j) (STW59.EIdx j))) := rfl

/-- **The connecting map preserves the generator shape.** -/
theorem hasGeneratorShape_connect {j : ℕ} {a : STW59.StageAlgebra j}
    (h : HasGeneratorShape j a) : HasGeneratorShape (j + 1) (STW59.connect j a) := by
  obtain ⟨c, hc⟩ := h
  show ∃ _, _
  rw [toFunctionMatrix_connect, STW59.connectMatrix]
  generalize STW59.compressMat j
      (STW59.toFunctionMatrix (a : STW59.SectionAlgebra (STW59.baseX j) (STW59.EIdx j))) = N
  refine ⟨Matrix.fromBlocks (STW59.pullMat (STW59.baseYtrunc j) c) 0 0
      (STW59.constMat (STW59.baseY (j + 1)) N ⊗ₖ STW59.newLineY j), ?_⟩
  have hinner :
      Matrix.fromBlocks
          (STW59.pullMat (STW59.baseYproj (j + 1)) (STW59.pullMat (STW59.baseYtrunc j) c)) 0 0
          (STW59.pullMat (STW59.baseYproj (j + 1))
            (STW59.constMat (STW59.baseY (j + 1)) N ⊗ₖ STW59.newLineY j))
        = STW59.pullMat (STW59.baseYproj (j + 1))
            (Matrix.fromBlocks (STW59.pullMat (STW59.baseYtrunc j) c) 0 0
              (STW59.constMat (STW59.baseY (j + 1)) N ⊗ₖ STW59.newLineY j)) := by
    rw [STW59.pullMat_fromBlocks, STW59.pullMat_zero, STW59.pullMat_zero]
  rw [hc, STW59.pullMat_fromBlocks, STW59.pullMat_zero, STW59.pullMat_zero,
    pullMat_baseProj_genMatAt, STW59.pullMat_comp, STW59.baseYproj_comp_baseProj,
    ← STW59.pullMat_comp, STW59.newLine_eq_pullMat,
    ← STW59.pullMat_constMat (STW59.baseYproj (j + 1)) N, ← STW59.pullMat_kronecker,
    reindex_eIdxSucc_fromBlocks, hinner]
  rfl

/-- **The generator has the shape at every stage.** -/
theorem hasGeneratorShape_climb (j : ℕ) :
    HasGeneratorShape j (lixTower.climb j 0 genStage) := by
  induction j with
  | zero =>
      rw [CStarTower.climb_self]
      exact hasGeneratorShape_zero
  | succ i ih =>
      rw [lixTower.climb_succ (Nat.zero_le i), lixTower_succHom]
      exact hasGeneratorShape_connect ih

end

end LIX
end K1Injectivity
