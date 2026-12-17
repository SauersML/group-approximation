/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.Analysis.LIXLemmaSixGenerator

/-! # The shape of the generator along the tower -/

@[expose] public section

-- Some types are compared after unfolding their definitions.
set_option backward.isDefEq.respectTransparency.types false

namespace K1Injectivity
namespace LIX

open scoped Matrix ComplexOrder CStarAlgebra

set_option linter.unusedSectionVars false

noncomputable section

/-! ## The generator read at an arbitrary stage -/

theorem continuous_genMatFunAt (j : ℕ) :
    Continuous fun w : STW59.baseX j =>
      genU2 (equatorEmb (w.1 : EuclideanSpace ℝ (Fin 5))) :=
  continuous_genU2
    (continuous_equatorEmb.comp (continuous_subtypeVal.comp continuous_fst))
    (fun w => equatorEmb_mem w.1.2)
    (fun _ => equatorEmb_ne_neg_one _)
    (fun _ => equatorEmb_ne_one _)

/-- The generator as a `2 × 2` matrix of continuous functions on `X_j`. -/
def genMatAt (j : ℕ) : Matrix (Fin 2) (Fin 2) C(STW59.baseX j, ℂ) :=
  Matrix.of fun i k =>
    ⟨fun w => genU2 (equatorEmb (w.1 : EuclideanSpace ℝ (Fin 5))) i k,
      (continuous_genMatFunAt j).matrix_elem i k⟩

@[simp]
theorem matEval_genMatAt (j : ℕ) (w : STW59.baseX j) :
    STW59.matEval w (genMatAt j) = genU2 (equatorEmb (w.1 : EuclideanSpace ℝ (Fin 5))) := rfl

theorem genMatAt_zero : genMatAt 0 = genMat := rfl

theorem pullMat_baseProj_genMatAt (j : ℕ) :
    STW59.pullMat (STW59.baseProj j) (genMatAt j) = genMatAt (j + 1) := by
  refine STW59.matrix_ext_of_matEval fun w => ?_
  rw [STW59.matEval_pullMat, matEval_genMatAt, matEval_genMatAt]
  rfl

/-! ## The shape predicate -/

/-- **`a` has the generator shape at stage `j`**: its `𝟏²` block is the
generator, which depends only on the `S⁴` coordinate, and its `H` block is
pulled back from `Y_j`, so it does not depend on `S⁴` at all.

Corollary 4 is
proved for every element of this shape, and the shape is preserved by
`connect`, so the composite `φ_{0,j}` never leaves it. -/
def HasGeneratorShape (j : ℕ) (a : STW59.StageAlgebra j) : Prop :=
  ∃ c : Matrix (STW59.HIdx j) (STW59.HIdx j) C(STW59.baseY j, ℂ),
    STW59.toFunctionMatrix (a : STW59.SectionAlgebra (STW59.baseX j) (STW59.EIdx j))
      = Matrix.fromBlocks (genMatAt j) 0 0 (STW59.pullMat (STW59.baseYproj j) c)

/-- At stage zero the `H` block is empty, so the generator itself has the
shape. -/
theorem hasGeneratorShape_zero : HasGeneratorShape 0 genStage := by
  refine ⟨0, ?_⟩
  rw [coe_genStage, STW59.toFunctionMatrix_ofFunctionMatrix, STW59.blockUnitary_def,
    STW59.Hproj_zero, STW59.pullMat_zero, genMatAt_zero]

end

end LIX
end K1Injectivity
