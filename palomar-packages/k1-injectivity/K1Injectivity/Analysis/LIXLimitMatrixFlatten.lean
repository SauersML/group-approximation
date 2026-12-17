/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.Analysis.LIXLimitMatrixTransport

/-! # Flattening `M₂(M₂(A))` to `M₄(A)` -/

@[expose] public section

-- Some types are compared after unfolding their definitions.
set_option backward.isDefEq.respectTransparency.types false

namespace K1Injectivity

namespace LIX

universe u

noncomputable section

/- The nested matrix algebra `M₂(M₂(A))` needs the order on `M₂(A)`, which needs the order on
`A`, and the search for either can pick up a competing instance or run out of budget. -/
attribute [local instance 100000] K1Injectivity.LIX.instSpectralPartialOrder
                                  K1Injectivity.LIX.instSpectralStarOrderedRing

variable {A : Type u} [CStarAlgebra A]

example : CStarAlgebra (CStarMat 2 A) := inferInstance
example : CStarAlgebra (CStarMat 4 A) := inferInstance
example : CStarAlgebra (CStarMat 2 (CStarMat 2 A)) := inferInstance

/-! ### The missing `map_star` for `Matrix.comp` -/

/-- `Matrix.comp` intertwines the involutions: flattening a block conjugate transpose gives the
conjugate transpose of the flattening.  Definitional at every entry. -/
theorem matrixComp_star (M : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) A)) :
    Matrix.comp (Fin 2) (Fin 2) (Fin 2) (Fin 2) A (star M)
      = star (Matrix.comp (Fin 2) (Fin 2) (Fin 2) (Fin 2) A M) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  rfl

def matrixCompStarAlgEquiv (A : Type u) [CStarAlgebra A] :
    Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) A) ≃⋆ₐ[ℂ]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A :=
  { (Matrix.compAlgEquiv (Fin 2) (Fin 2) A ℂ).toRingEquiv with
    map_star' := matrixComp_star
    map_smul' := fun _ _ => rfl }

/-- `Fin 2 × Fin 2 ≃ Fin 4`.  `finProdFinEquiv` lands in `Fin (2 * 2)`, which is `Fin 4` by
reduction of the numeral. -/
def finTwoTwo : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv

/-! ### The flattening -/

variable (A) in
/-- **The flattening `M₂(M₂(A)) ≃⋆ₐ[ℂ] M₄(A)`**: compose `Matrix.comp` with the reindexing
`Fin 2 × Fin 2 ≃ Fin 4`. -/
def flattenTwoTwo : CStarMat 2 (CStarMat 2 A) ≃⋆ₐ[ℂ] CStarMat 4 A :=
  (matrixCompStarAlgEquiv A).trans (CStarMatrix.reindexₐ ℂ A finTwoTwo)

variable (A) in
/-- The inverse of the flattening as a unital ⋆-homomorphism. -/
def unflattenHom : CStarMat 4 A →⋆ₐ[ℂ] CStarMat 2 (CStarMat 2 A) :=
  (flattenTwoTwo A).symm.toStarAlgHom

end

end LIX

end K1Injectivity
