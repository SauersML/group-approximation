/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SoficSectionConjecture.Library.Analysis.CStarTensorProductSpatial

/-!
# Concretely represented C⋆-algebras and the cross-norm property
-/

@[expose] public section

namespace GroupApproximation
namespace CStarTensor

open scoped InnerProductSpace TensorProduct

universe u v w x

/-! ## ⋆-representations on Hilbert spaces -/

/-- **A ⋆-homomorphism into `B(H)` for a Hilbert space `H` is a
⋆-representation** in the sense of `StarRep`.  The `IsAdjoint` field is the
defining property of the adjoint, since `star` on `H →L[ℂ] H` *is* the
adjoint. -/
noncomputable def StarRep.ofStarAlgHom {A : Type u} [Ring A] [StarRing A]
    [Algebra ℂ A] {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (φ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) : StarRep A H where
  hom := φ.toAlgHom
  isAdjoint_star a := by
    intro x y
    have h1 : (φ.toAlgHom) (star a)
        = ContinuousLinearMap.adjoint (φ.toAlgHom a) := by
      show φ (star a) = ContinuousLinearMap.adjoint (φ a)
      rw [map_star, ContinuousLinearMap.star_eq_adjoint]
    rw [h1, ContinuousLinearMap.adjoint_inner_right]

@[simp] theorem StarRep.ofStarAlgHom_hom_apply {A : Type u} [Ring A] [StarRing A]
    [Algebra ℂ A] {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (φ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (a : A) :
    (StarRep.ofStarAlgHom φ).hom a = φ a := rfl

/-! ## The cross-norm property -/

variable {A : Type u} {B : Type v} [CStarAlgebra A] [CStarAlgebra B]
variable {H : Type w} {K : Type x} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

end CStarTensor
end GroupApproximation
