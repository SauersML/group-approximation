/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SoficSectionConjecture.Library.Analysis.CStarTensorProductAdjointable

/-!
# C⋆-seminorms on a complex ⋆-algebra, and the ones coming from representations
-/

@[expose] public section

namespace GroupApproximation
namespace CStarTensor

open scoped InnerProductSpace

universe u v

/-! ## C⋆-seminorms -/

/-- A **C⋆-seminorm** on a complex ⋆-algebra: a submultiplicative seminorm
satisfying the C⋆-identity.

Star-invariance is not assumed; it follows (`IsCStarSeminorm.map_star`). -/
structure IsCStarSeminorm {A : Type u} [Ring A] [StarRing A] [Algebra ℂ A]
    (p : A → ℝ) : Prop where
  /-- A seminorm is nonnegative. -/
  nonneg : ∀ a : A, 0 ≤ p a
  /-- The triangle inequality. -/
  add_le : ∀ a b : A, p (a + b) ≤ p a + p b
  /-- Absolute homogeneity for the complex scalars. -/
  smul : ∀ (c : ℂ) (a : A), p (c • a) = ‖c‖ * p a
  /-- Submultiplicativity. -/
  mul_le : ∀ a b : A, p (a * b) ≤ p a * p b
  /-- The C⋆-identity. -/
  cstar : ∀ a : A, p (star a * a) = p a * p a

namespace IsCStarSeminorm

variable {A : Type u} [Ring A] [StarRing A] [Algebra ℂ A] {p : A → ℝ}

/-- A C⋆-seminorm vanishes at zero. -/
theorem map_zero (h : IsCStarSeminorm p) : p 0 = 0 := by
  have hz : ((0 : ℂ) • (0 : A)) = (0 : A) := by rw [zero_smul]
  have := h.smul 0 0
  rw [hz] at this
  simpa using this

/-- One half of star-invariance.  If `p a = 0` this is nonnegativity, and
otherwise it is cancellation in the C⋆-identity against submultiplicativity. -/
theorem le_map_star (h : IsCStarSeminorm p) (a : A) : p a ≤ p (star a) := by
  have hkey : p a * p a ≤ p (star a) * p a := by
    have h1 : p (star a * a) ≤ p (star a) * p a := h.mul_le (star a) a
    rwa [h.cstar a] at h1
  rcases eq_or_lt_of_le (h.nonneg a) with hzero | hpos
  · rw [← hzero]
    exact h.nonneg (star a)
  · exact le_of_mul_le_mul_right hkey hpos

/-- **A C⋆-seminorm is star-invariant.**  This is a theorem, not an axiom. -/
theorem map_star (h : IsCStarSeminorm p) (a : A) : p (star a) = p a := by
  refine le_antisymm ?_ (h.le_map_star a)
  have h1 : p (star a) ≤ p (star (star a)) := h.le_map_star (star a)
  rwa [star_star] at h1

end IsCStarSeminorm

/-- A **C⋆-norm** on a complex ⋆-algebra: a definite C⋆-seminorm. -/
structure IsCStarNorm {A : Type u} [Ring A] [StarRing A] [Algebra ℂ A]
    (p : A → ℝ) : Prop where
  /-- The underlying C⋆-seminorm.  Spelled as a field rather than by
  `extends`, so that the declaration is insensitive to the Lean version's
  placement of the `extends` clause relative to the `: Prop` ascription. -/
  isCStarSeminorm : IsCStarSeminorm p
  /-- Definiteness. -/
  eq_zero : ∀ a : A, p a = 0 → a = 0

/-! ## Representations by adjointable operators -/

/-- A **⋆-representation** of a complex ⋆-algebra `A` on an inner product
space `V`: an algebra homomorphism into the bounded operators, whose value at
`star a` is an adjoint of its value at `a`.

The target `V →L[ℂ] V` is not a `StarRing` unless `V` is complete, which is
why the ⋆-compatibility is carried by the unbundled relation `IsAdjoint`
rather than by asking for a `StarAlgHom`.  On a Hilbert space this is exactly
a ⋆-homomorphism into `B(V)`. -/
structure StarRep (A : Type u) (V : Type v) [Ring A] [StarRing A] [Algebra ℂ A]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  /-- The underlying algebra homomorphism. -/
  hom : A →ₐ[ℂ] (V →L[ℂ] V)
  /-- The image of `star a` is an adjoint of the image of `a`. -/
  isAdjoint_star : ∀ a : A, IsAdjoint (hom a) (hom (star a))

namespace StarRep

variable {A : Type u} {V : Type v} [Ring A] [StarRing A] [Algebra ℂ A]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The operator seminorm attached to a ⋆-representation.

`noncomputable` because the operator norm on `V →L[ℂ] V` is
(`ContinuousLinearMap.hasOpNorm` is a `noncomputable` instance); nothing here
is meant to be evaluated. -/
noncomputable def seminorm (π : StarRep A V) : A → ℝ := fun a ↦ ‖π.hom a‖

@[simp] theorem seminorm_apply (π : StarRep A V) (a : A) :
    π.seminorm a = ‖π.hom a‖ := rfl

/-- The seminorm of a product is submultiplicative. -/
theorem seminorm_mul_le (π : StarRep A V) (a b : A) :
    π.seminorm (a * b) ≤ π.seminorm a * π.seminorm b := by
  have hmul : π.hom (a * b) = π.hom a * π.hom b := map_mul π.hom a b
  have hcomp : π.hom a * π.hom b = (π.hom a).comp (π.hom b) := rfl
  show ‖π.hom (a * b)‖ ≤ ‖π.hom a‖ * ‖π.hom b‖
  rw [hmul, hcomp]
  exact norm_comp_le_mul (π.hom a) (π.hom b)

/-- **The C⋆-identity for the operator seminorm of a ⋆-representation.** -/
theorem seminorm_star_mul_self (π : StarRep A V) (a : A) :
    π.seminorm (star a * a) = π.seminorm a * π.seminorm a := by
  have hmul : π.hom (star a * a) = π.hom (star a) * π.hom a :=
    map_mul π.hom (star a) a
  have hcomp : π.hom (star a) * π.hom a = (π.hom (star a)).comp (π.hom a) := rfl
  show ‖π.hom (star a * a)‖ = ‖π.hom a‖ * ‖π.hom a‖
  rw [hmul, hcomp]
  exact (π.isAdjoint_star a).norm_comp_self

/-- **The operator seminorm of a ⋆-representation is a C⋆-seminorm.** -/
theorem isCStarSeminorm (π : StarRep A V) : IsCStarSeminorm π.seminorm where
  nonneg a := norm_nonneg (π.hom a)
  add_le a b := by
    show ‖π.hom (a + b)‖ ≤ ‖π.hom a‖ + ‖π.hom b‖
    rw [map_add π.hom a b]
    exact norm_add_le (π.hom a) (π.hom b)
  smul c a := by
    show ‖π.hom (c • a)‖ = ‖c‖ * ‖π.hom a‖
    rw [map_smul π.hom c a, norm_smul]
  mul_le := π.seminorm_mul_le
  cstar := π.seminorm_star_mul_self

end StarRep

end CStarTensor
end GroupApproximation
