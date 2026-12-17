/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SoficSectionConjecture.Library.Kazhdan.HilbertComplexification

/-!
# Real orthogonal representations as complex operator representations
-/

@[expose] public section

namespace GroupApproximation

namespace RealToComplexUnitaryRepresentation

noncomputable section

universe u v

variable {G : Type u} [Group G]
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

/-- The unitary-operator representation obtained by complexifying a real
orthogonal representation. -/
def complexifiedUnitaryRepresentation
    (rho : G →* (E ≃ₗᵢ[ℝ] E)) :
    G →* unitary
      (Complexification E →L[ℂ] Complexification E) :=
  Unitary.linearIsometryEquiv.symm.toMonoidHom.comp
    (Complexification.mapHom rho)

/-- Coercing the complexified unitary to a bounded operator recovers the
complexified linear isometry. -/
@[simp] theorem complexifiedUnitaryRepresentation_coe
    (rho : G →* (E ≃ₗᵢ[ℝ] E)) (g : G) :
    ((complexifiedUnitaryRepresentation rho g :
        unitary (Complexification E →L[ℂ] Complexification E)) :
      Complexification E →L[ℂ] Complexification E) =
        Complexification.mapHom rho g :=
  rfl

/-- Pointwise form of the operator bridge: the complexified representation
acts separately on the real and imaginary coordinates. -/
@[simp] theorem complexifiedUnitaryRepresentation_apply
    (rho : G →* (E ≃ₗᵢ[ℝ] E)) (g : G)
    (v : Complexification E) :
    ((complexifiedUnitaryRepresentation rho g :
        unitary (Complexification E →L[ℂ] Complexification E)) :
      Complexification E →L[ℂ] Complexification E) v =
        Complexification.mk (rho g v.re) (rho g v.im) :=
  rfl

/-- The same representation with the unitary subtype forgotten, as a monoid
homomorphism into the complex C-star algebra of bounded operators. -/
def complexifiedOperatorRepresentation
    (rho : G →* (E ≃ₗᵢ[ℝ] E)) :
    G →* (Complexification E →L[ℂ] Complexification E) where
  toFun g := complexifiedUnitaryRepresentation rho g
  map_one' := congrArg
    (fun u : unitary (Complexification E →L[ℂ] Complexification E) ↦
      (u : Complexification E →L[ℂ] Complexification E))
    (map_one (complexifiedUnitaryRepresentation rho))
  map_mul' g h := congrArg
    (fun u : unitary (Complexification E →L[ℂ] Complexification E) ↦
      (u : Complexification E →L[ℂ] Complexification E))
    (map_mul (complexifiedUnitaryRepresentation rho) g h)

@[simp] theorem complexifiedOperatorRepresentation_apply
    (rho : G →* (E ≃ₗᵢ[ℝ] E)) (g : G)
    (v : Complexification E) :
    complexifiedOperatorRepresentation rho g v =
      Complexification.mk (rho g v.re) (rho g v.im) :=
  rfl

/-- A real vector embedded with zero imaginary coordinate has exactly the
same displacement after complexification. -/
theorem norm_complexified_displacement_mk_zero
    (rho : G →* (E ≃ₗᵢ[ℝ] E)) (g : G) (x : E) :
    ‖complexifiedOperatorRepresentation rho g
          (Complexification.mk x 0) - Complexification.mk x 0‖ =
      ‖rho g x - x‖ := by
  rw [complexifiedOperatorRepresentation_apply]
  simp only [Complexification.re_mk, Complexification.im_mk, map_zero]
  exact Complexification.norm_mk_sub_mk (rho g x) x

end

end RealToComplexUnitaryRepresentation

end GroupApproximation
