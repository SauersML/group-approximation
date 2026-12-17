/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SoficSectionConjecture.Library.Analysis.CStarTensorProductSeminorm

/-!
# Star-stable ideals, quotients, and suprema of C⋆-seminorms
-/

@[expose] public section

namespace GroupApproximation
namespace CStarTensor

universe u v

/-! ## Star-stable ideals and the involution on the quotient -/

/-- A two-sided ideal of a ⋆-ring that is closed under the involution.  This is
what is needed for the quotient ring to carry an involution; Mathlib has no
such class and no `StarRing` structure on any ring quotient. -/
class IsStarStable {A : Type u} [Ring A] [StarRing A] (I : Ideal A) : Prop where
  /-- The ideal is closed under the involution. -/
  star_mem : ∀ {a : A}, a ∈ I → star a ∈ I

section StarQuotient

variable {A : Type u} [Ring A] [StarRing A] (I : Ideal A) [I.IsTwoSided]
  [IsStarStable I]

def quotientStarHom : A →+ A ⧸ I :=
  (Ideal.Quotient.mk I).toAddMonoidHom.comp starAddEquiv.toAddMonoidHom

theorem toAddSubgroup_le_quotientStarHom_ker :
    I.toAddSubgroup ≤ (quotientStarHom I).ker := by
  intro a ha
  change Ideal.Quotient.mk I (star a) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact IsStarStable.star_mem ha

/-- The involution descends to the quotient by a star-stable two-sided
ideal. -/
noncomputable instance quotientStar : Star (A ⧸ I) where
  star := QuotientAddGroup.lift I.toAddSubgroup (quotientStarHom I)
    (toAddSubgroup_le_quotientStarHom_ker I)

@[simp] theorem quotient_star_mk (a : A) :
    star (Ideal.Quotient.mk I a) = Ideal.Quotient.mk I (star a) :=
  QuotientAddGroup.lift_mk _ _ _

noncomputable instance quotientInvolutiveStar : InvolutiveStar (A ⧸ I) where
  star_involutive x := by
    induction x using QuotientAddGroup.induction_on with
    | _ a =>
      change star (star (Ideal.Quotient.mk I a)) = Ideal.Quotient.mk I a
      rw [quotient_star_mk, quotient_star_mk, star_star]

/-- **The quotient of a ⋆-ring by a star-stable two-sided ideal is a
⋆-ring.** -/
noncomputable instance quotientStarRing : StarRing (A ⧸ I) where
  star_add x y := by
    induction x using QuotientAddGroup.induction_on with
    | _ a =>
      induction y using QuotientAddGroup.induction_on with
      | _ b =>
        change star (Ideal.Quotient.mk I (a + b)) =
          star (Ideal.Quotient.mk I a) + star (Ideal.Quotient.mk I b)
        rw [quotient_star_mk, quotient_star_mk, quotient_star_mk, star_add]
        rfl
  star_mul x y := by
    induction x using QuotientAddGroup.induction_on with
    | _ a =>
      induction y using QuotientAddGroup.induction_on with
      | _ b =>
        change star (Ideal.Quotient.mk I (a * b)) =
          star (Ideal.Quotient.mk I b) * star (Ideal.Quotient.mk I a)
        rw [quotient_star_mk, quotient_star_mk, quotient_star_mk]
        rw [show star (a * b) = star b * star a from StarMul.star_mul a b]
        rfl

end StarQuotient

section QuotientScalars

variable {A : Type u} [Ring A] [Algebra ℂ A] (I : Ideal A) [I.IsTwoSided]

end QuotientScalars

/-! ## The norm of a C⋆-algebra, and pullbacks -/

/-! ## Pullback of a C⋆-seminorm -/

/-- **A C⋆-seminorm pulls back along a ⋆-homomorphism.**  With
`StarRep.isCStarSeminorm` this says that composing a representation with a
⋆-homomorphism again gives a C⋆-seminorm, which is the shape every
functoriality statement about tensor norms starts from. -/
theorem IsCStarSeminorm.comp {A : Type u} {B : Type v}
    [Ring A] [StarRing A] [Algebra ℂ A] [Ring B] [StarRing B] [Algebra ℂ B]
    {p : B → ℝ} (hp : IsCStarSeminorm p) (f : A →⋆ₐ[ℂ] B) :
    IsCStarSeminorm (fun a ↦ p (f a)) where
  nonneg a := hp.nonneg (f a)
  add_le a b := by simpa only [map_add] using hp.add_le (f a) (f b)
  smul c a := by simpa only [map_smul] using hp.smul c (f a)
  mul_le a b := by simpa only [map_mul] using hp.mul_le (f a) (f b)
  cstar a := by
    show p (f (star a * a)) = p (f a) * p (f a)
    -- `map_star` unqualified would resolve to `IsCStarSeminorm.map_star`
    -- (`p (star a) = p a`), because declaring `IsCStarSeminorm.comp` opens that
    -- namespace inside its own body; the mathlib lemma is reached through its
    -- class, since the root `map_star` is only an `export` alias.
    rw [map_mul f (star a) a, StarHomClass.map_star f a]
    exact hp.cstar (f a)

/-! ## Suprema of C⋆-seminorms

The
C⋆-identity is not literally inherited from the members, because a supremum of
products is not a product of suprema.  What makes it work is that `t ↦ t²` is
an order isomorphism of `[0, ∞)`, and the cleanest way to use that without any
continuity lemma is to run the nontrivial inequality through `Real.sqrt`. -/

section Sup

variable {A : Type u} [Ring A] [StarRing A] [Algebra ℂ A]
variable {ι : Type v}

end Sup

/-! ## The null ideal, and the induced C⋆-norm on the quotient -/

namespace IsCStarSeminorm

variable {A : Type u} [Ring A] [StarRing A] [Algebra ℂ A] {p : A → ℝ}

theorem map_neg (h : IsCStarSeminorm p) (a : A) : p (-a) = p a := by
  have h1 := h.smul (-1 : ℂ) a
  rw [neg_one_smul] at h1
  simpa using h1

end IsCStarSeminorm

end CStarTensor
end GroupApproximation
