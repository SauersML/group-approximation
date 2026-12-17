/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SoficSectionConjecture.Library.Analysis.CStarNormBundled
public import SoficSectionConjecture.Library.Analysis.CStarStateGNS
public import SoficSectionConjecture.Library.Analysis.CStarTakesakiCoefficient

/-!
# The cyclic half of Takesaki's identification: one leg at a time

Used for a theorem of M. Takesaki on tensor products of C⋆-algebras.
-/

@[expose] public section

namespace GroupApproximation
namespace CStarTensor

open CStarState
open scoped InnerProductSpace TensorProduct

universe u v w x

/-! ## From the adjoint relation to a ⋆-homomorphism, on a complete space -/

section ToStarAlgHom

variable {A : Type u} [Ring A] [StarRing A] [Algebra ℂ A]
variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- On a complete space, the adjoint relation names the adjoint. -/
theorem IsAdjoint.eq_adjoint {T S : H →L[ℂ] H} (h : IsAdjoint T S) :
    S = ContinuousLinearMap.adjoint T := by
  ext y
  refine ext_inner_left (𝕜 := ℂ) fun v => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact (h v y).symm

/-- A ⋆-representation on a complete space is a ⋆-homomorphism into `B(H)`:
the adjoint relation supplies `map_star`. -/
noncomputable def StarRep.toStarAlgHom (π : StarRep A H) :
    A →⋆ₐ[ℂ] (H →L[ℂ] H) :=
  { π.hom with
    map_star' := fun a => by
      show π.hom (star a) = star (π.hom a)
      rw [ContinuousLinearMap.star_eq_adjoint]
      exact (π.isAdjoint_star a).eq_adjoint }

@[simp] theorem StarRep.toStarAlgHom_apply (π : StarRep A H) (a : A) :
    π.toStarAlgHom a = π.hom a := rfl

end ToStarAlgHom

section Contractive

variable {A : Type u} [CStarAlgebra A]
variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- A ⋆-representation of a C⋆-algebra on a complete space is contractive:
it is a ⋆-homomorphism into the C⋆-algebra `B(H)`. -/
theorem StarRep.norm_hom_apply_le (π : StarRep A H) (a : A) :
    ‖π.hom a‖ ≤ ‖a‖ := by
  have h := NonUnitalStarAlgHom.norm_apply_le π.toStarAlgHom a
  simpa using h

/-- The vector state of a unit vector under a ⋆-representation on a
complete space. -/
noncomputable def stateOfVector (π : StarRep A H) (ζ : H) (hζ : ‖ζ‖ = 1) :
    State A where
  toCLM := LinearMap.mkContinuous (vecFunctional π ζ ζ) 1 fun a => by
    rw [one_mul, vecFunctional_apply]
    calc ‖⟪ζ, π.hom a ζ⟫_ℂ‖
        ≤ ‖ζ‖ * ‖π.hom a ζ‖ := norm_inner_le_norm _ _
      _ ≤ ‖ζ‖ * (‖π.hom a‖ * ‖ζ‖) := by
          gcongr
          exact (π.hom a).le_opNorm ζ
      _ = ‖π.hom a‖ := by rw [hζ]; ring
      _ ≤ ‖a‖ := π.norm_hom_apply_le a
  map_one := by
    show vecFunctional π ζ ζ 1 = 1
    rw [vecFunctional_apply, map_one, one_apply_eq_self,
      inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hζ]
    norm_num
  norm_le := LinearMap.mkContinuous_norm_le _ zero_le_one _

@[simp] theorem stateOfVector_apply (π : StarRep A H) (ζ : H)
    (hζ : ‖ζ‖ = 1) (a : A) :
    (stateOfVector π ζ hζ).toCLM a = ⟪ζ, π.hom a ζ⟫_ℂ := rfl

end Contractive

/-! ## The one-sided GNS supremum -/

section LeftSup

variable {A : Type u} [CStarAlgebra A] [Nontrivial A]
variable {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
variable {K : Type x} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

end LeftSup

/-! ## The coefficient bound through the vector state -/

section CoefficientBound

variable {A : Type u} [CStarAlgebra A] [Nontrivial A]
variable {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
variable {K : Type x} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

end CoefficientBound

/-! ## Cyclic subspaces -/

section Cyclic

variable {A : Type u} [CStarAlgebra A] [Nontrivial A]
variable {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
variable {K : Type x} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

end Cyclic

/-! ## Orthogonality under the product representation -/

section Orthogonal

variable {A : Type u} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
variable {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type x} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

end Orthogonal

/-! ## The induction, and the one-leg domination -/

section MainInduction

variable {A : Type u} [CStarAlgebra A] [Nontrivial A]
variable {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
variable {K : Type x} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

end MainInduction

end CStarTensor
end GroupApproximation
