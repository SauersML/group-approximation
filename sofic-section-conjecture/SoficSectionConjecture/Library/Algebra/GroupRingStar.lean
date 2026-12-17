/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The involution on the group ring
-/

@[expose] public section

namespace GroupApproximation
namespace GroupRingStar

open scoped MonoidAlgebra

universe u v w

/-! ## The involution -/

section Involution

variable {R : Type u} {G : Type v} [Semiring R] [StarRing R] [Group G]

/-- The involution of the group ring: `(Σ c_g g)^* = Σ (star c_g) g⁻¹`.  It is
defined coefficientwise, by inverting the domain and conjugating the values, so
that `coeff_star` below is definitional. -/
noncomputable instance instStar : Star (MonoidAlgebra R G) where
  star x :=
    .ofCoeff (Finsupp.mapRange star (star_zero R) (x.coeff.equivMapDomain (Equiv.inv G)))

/-- The defining property: the coefficient of `star x` at `g` is the conjugate
of the coefficient of `x` at `g⁻¹`. -/
@[simp] theorem coeff_star (x : MonoidAlgebra R G) (g : G) :
    (star x).coeff g = star (x.coeff g⁻¹) := rfl

/-- The involution on a single term.

Proved coefficientwise rather than by rewriting the definition: the `Equiv.inv`
inside the definition does not reduce at `rw`'s reducible transparency, so a
route through `Finsupp.equivMapDomain_single` would end on a goal that `rw`
closes or does not close depending on that transparency.  Reading both sides at
a point avoids the question. -/
@[simp] theorem star_single (g : G) (c : R) :
    star (MonoidAlgebra.single g c) = MonoidAlgebra.single g⁻¹ (star c) := by
  ext h
  rw [coeff_star, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single]
  by_cases hgh : g⁻¹ = h
  · rw [← hgh, inv_inv, Finsupp.single_eq_same, Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne (fun hcon => hgh (by rw [← hcon, inv_inv])),
      Finsupp.single_eq_of_ne (Ne.symm hgh), star_zero]

theorem star_zero' : star (0 : MonoidAlgebra R G) = 0 := by
  ext g
  simp

theorem star_add' (x y : MonoidAlgebra R G) : star (x + y) = star x + star y := by
  ext g
  simp

theorem star_involutive' :
    Function.Involutive (star : MonoidAlgebra R G → MonoidAlgebra R G) := by
  intro x
  ext g
  simp

/-- Anti-multiplicativity, with the left factor a single term.  This is the
inner half of the induction: `star` is additive, so both sides are additive in
the right factor, and on a pair of single terms the statement is
`(gh)⁻¹ = h⁻¹g⁻¹` together with anti-multiplicativity in `R`. -/
theorem star_single_mul (g : G) (c : R) (y : MonoidAlgebra R G) :
    star (MonoidAlgebra.single g c * y) = star y * star (MonoidAlgebra.single g c) := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => rw [mul_zero, star_zero', zero_mul]
  | add a b ha hb => rw [mul_add, star_add', ha, hb, star_add', add_mul]
  | single h d =>
      rw [MonoidAlgebra.single_mul_single, star_single, star_single, star_single,
        MonoidAlgebra.single_mul_single, mul_inv_rev, star_mul]

/-- **The involution is anti-multiplicative.** -/
theorem star_mul' (x y : MonoidAlgebra R G) : star (x * y) = star y * star x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [zero_mul, star_zero', mul_zero]
  | add a b ha hb => rw [add_mul, star_add', ha, hb, star_add', mul_add]
  | single g c => exact star_single_mul g c y

/-- **The group ring is a `*`-ring.**  `InvolutiveStar` and `StarMul` are the
parents of `StarRing`, so they come with this instance; the `Star` parent is the
one declared above. -/
noncomputable instance instStarRing : StarRing (MonoidAlgebra R G) where
  star_involutive := star_involutive'
  star_mul := star_mul'
  star_add := star_add'

end Involution

/-! ## Compatibility with the scalars -/

section Scalars

variable {R : Type u} {G : Type v} [CommSemiring R] [StarRing R] [Group G]

/-- **`star` is conjugate-linear.**  Over `ℂ` this is the statement that
`(c · x)^* = conj(c) · x^*`. -/
instance instStarModule : StarModule R (MonoidAlgebra R G) where
  star_smul r x := by
    ext g
    rw [coeff_star, MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_smul_apply,
      coeff_star, smul_eq_mul, smul_eq_mul, star_mul, mul_comm]

end Scalars

/-! ## Lifting a `*`-representation

`MonoidAlgebra.lift` extends a monoid homomorphism `G →* B` to an algebra
homomorphism on the group ring.  If the homomorphism is a `*`-representation ---
`star (f g) = f g⁻¹`, which is exactly unitarity of the values --- then the
extension is a `*`-algebra homomorphism. -/

section Lift

variable {R : Type u} {G : Type v} {B : Type w}
variable [CommSemiring R] [StarRing R] [Group G]
variable [Semiring B] [Algebra R B] [StarRing B] [StarModule R B]

/-- The inverse of a unitary, read in the ambient ring, is its star.  A local
copy of `Sofic/TorsionSpectralCollapse.unitary_coe_inv`, which this module does
not import because that file sits above it in the layering. -/
theorem coe_unitary_inv {A : Type w} [Monoid A] [StarMul A] (u : unitary A) :
    ((u⁻¹ : unitary A) : A) = star (u : A) := by
  have hba : ((u⁻¹ : unitary A) : A) * (u : A) = 1 := by
    have h0 : (((u⁻¹ * u : unitary A)) : A) = ((1 : unitary A) : A) :=
      congrArg (fun z : unitary A ↦ (z : A)) (inv_mul_cancel u)
    calc ((u⁻¹ : unitary A) : A) * (u : A) =
        (((u⁻¹ * u : unitary A)) : A) := rfl
      _ = ((1 : unitary A) : A) := h0
      _ = 1 := rfl
  exact left_inv_eq_right_inv hba u.prop.2

end Lift

end GroupRingStar
end GroupApproximation
