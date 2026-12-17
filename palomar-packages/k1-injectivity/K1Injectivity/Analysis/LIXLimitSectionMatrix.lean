/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.Analysis.LIXLimitMatrixTransport
public import K1Injectivity.Analysis.LIXStageAlgebra

/-! # The second Fubini: `M_ι(C(X, ℂ)) ≃⋆ₐ[ℂ] C(X, M_ι(ℂ))` -/

@[expose] public section

-- Some types are compared after unfolding their definitions.
set_option backward.isDefEq.respectTransparency.types false

namespace K1Injectivity

namespace LIX

noncomputable section

open scoped ComplexOrder

attribute [local instance 100000] K1Injectivity.LIX.instSpectralPartialOrder
                                  K1Injectivity.LIX.instSpectralStarOrderedRing

section Equiv

variable {X : Type*} [TopologicalSpace X] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The section–matrix identification**, bundled: a matrix of continuous scalar functions is
the same thing as a continuous matrix-valued function. -/
def sectionMatrixEquiv : CStarMatrix ι ι C(X, ℂ) ≃⋆ₐ[ℂ] STW59.SectionAlgebra X ι where
  toFun M := STW59.ofFunctionMatrix M
  invFun a := STW59.toFunctionMatrix a
  left_inv M := STW59.toFunctionMatrix_ofFunctionMatrix M
  right_inv a := STW59.ofFunctionMatrix_toFunctionMatrix a
  map_mul' M N := STW59.ofFunctionMatrix_mul M N
  map_add' M N := STW59.ofFunctionMatrix_add M N
  map_star' M := STW59.ofFunctionMatrix_star M
  map_smul' c M := STW59.ofFunctionMatrix_smul c M

@[simp] theorem sectionMatrixEquiv_apply (M : CStarMatrix ι ι C(X, ℂ)) :
    sectionMatrixEquiv M = STW59.ofFunctionMatrix M := rfl

@[simp] theorem sectionMatrixEquiv_symm_apply (a : STW59.SectionAlgebra X ι) :
    (sectionMatrixEquiv (X := X) (ι := ι)).symm a = STW59.toFunctionMatrix a := rfl

@[simp] theorem sectionMatrixEquiv_apply_entry (M : CStarMatrix ι ι C(X, ℂ)) (x : X) (i j : ι) :
    sectionMatrixEquiv M x i j = M i j x := rfl

end Equiv

/-! ### Transport of `U₀` across the identification -/

section Transport

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The identification as a unital ⋆-homomorphism. -/
def sectionMatrixHom : CStarMatrix ι ι C(X, ℂ) →⋆ₐ[ℂ] STW59.SectionAlgebra X ι :=
  (sectionMatrixEquiv (X := X) (ι := ι)).toStarAlgHom

/-- Its inverse as a unital ⋆-homomorphism. -/
def sectionMatrixSymmHom : STW59.SectionAlgebra X ι →⋆ₐ[ℂ] CStarMatrix ι ι C(X, ℂ) :=
  (sectionMatrixEquiv (X := X) (ι := ι)).symm.toStarAlgHom

/-- **The direction the witness needs**: a pointwise null-homotopy over the base gives a
null-homotopy of the corresponding matrix of functions. -/
theorem sectionMatrixSymm_mem_unitaryComponentOne {v : unitary (STW59.SectionAlgebra X ι)}
    (hv : v ∈ unitaryComponentOne (STW59.SectionAlgebra X ι)) :
    unitaryHom (sectionMatrixSymmHom (X := X) (ι := ι)) v
      ∈ unitaryComponentOne (CStarMatrix ι ι C(X, ℂ)) :=
  unitaryHom_mem_unitaryComponentOne _ hv

end Transport

end

end LIX

end K1Injectivity
