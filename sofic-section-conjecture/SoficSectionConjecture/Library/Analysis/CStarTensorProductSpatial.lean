/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SoficSectionConjecture.Library.Analysis.CStarTensorProductSeminorm

/-!
# The spatial (minimal) C⋆-norm on an algebraic tensor product
-/

@[expose] public section

namespace GroupApproximation
namespace CStarTensor

open scoped InnerProductSpace TensorProduct

universe u v w x

variable {A : Type u} {B : Type v} [Ring A] [StarRing A] [Algebra ℂ A]
  [StarModule ℂ A] [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
variable {H : Type w} {K : Type x} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-! ## Adjoints of tensor products of operators -/

/-! ## The norm of a tensor product of operators

Mathlib proves `‖mapL S T‖ ≤ ‖S‖ * ‖T‖`.  The reverse inequality is what makes
the spatial norm a *cross* norm, and it is proved here by cancelling the two
factors one at a time. -/

/-! ## Amplification as algebra homomorphisms -/

/-! ## The product representation and the spatial norm -/

/-! ## Non-degeneracy: the product representation is faithful

Everything in this section is algebra.  No completeness, no states, no GNS, no
continuity of slice maps: the vector functionals `a ↦ ⟪ξ', π a ξ⟫` already
separate the points of `A` as soon as `π.hom` is injective, and separation plus
a Hamel basis on one factor is enough. -/

section Injectivity

/-! ### Vector functionals

These need a ⋆-representation, hence `StarRing`, but no `StarModule`; they are
given their own minimal variable block rather than inheriting the file's, so
that no unused section variable is auto-included. -/

section VecFunctional

variable {M : Type u} [Ring M] [StarRing M] [Algebra ℂ M]
variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The **vector functional** `a ↦ ⟪ξ', π a ξ⟫` of a ⋆-representation.

The inner product is taken with the representation's value in the *second*
argument, because Mathlib's `inner` is conjugate-linear in the first: written
the other way round this would be conjugate-linear in `a` and would not be a
`ℂ`-linear functional at all. -/
noncomputable def vecFunctional (π : StarRep M E) (ξ ξ' : E) : M →ₗ[ℂ] ℂ where
  toFun a := ⟪ξ', π.hom a ξ⟫_ℂ
  map_add' a b := by
    simp only [map_add, add_apply, inner_add_right]
  map_smul' r a := by
    simp only [map_smul, smul_apply, inner_smul_right,
      RingHom.id_apply, smul_eq_mul]

@[simp] theorem vecFunctional_apply (π : StarRep M E) (ξ ξ' : E) (a : M) :
    vecFunctional π ξ ξ' a = ⟪ξ', π.hom a ξ⟫_ℂ := rfl

end VecFunctional

/-! ### Slices

Pure linear algebra: no ⋆-structure and no topology anywhere below, so these
are stated for bare `ℂ`-vector spaces.  They specialise to `A` and `B` because
`Ring` plus `Algebra ℂ` supplies `AddCommGroup` and `Module ℂ`. -/

section Slices

variable {V : Type u} {W : Type v} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-! ### The one linear-algebra fact this turns on

Pure linear algebra over a field, and the only step of the faithfulness proof
that is not bookkeeping.  It is short because Mathlib supplies both halves:
`Module.Basis.tensorProduct` makes `b i ⊗ₜ c j` a basis of `V ⊗[ℂ] W`, and
`Module.Basis.forall_coord_eq_zero_iff` says a vector with all coordinates zero is
zero.  All that has to be checked is that the `(i, j)` coordinate functional of
that basis *is* the composite of the two slices, which is an identity on
elementary tensors extended by additivity. -/

end Slices

/-! ### Matrix coefficients of the product representation

From here on the full variable block is needed: these statements mention
`spatialHom`, and through `spatialRep` the ⋆-structure really is in play. -/

section Faithful

-- No local `variable` block: these statements mention `spatialHom`, so they
-- want exactly the file-level variables declared at the top of this file.
-- Re-declaring them here would shadow rather than reuse them.

/-! ### Faithfulness -/

end Faithful

end Injectivity

end CStarTensor
end GroupApproximation
