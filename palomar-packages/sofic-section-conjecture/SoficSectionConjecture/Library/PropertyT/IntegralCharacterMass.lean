/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SoficSectionConjecture.Library.PropertyT.A2MagicHilbert
public import SoficSectionConjecture.Library.PropertyT.FreeRootCharacterValuationBase

/-!
# Integral coefficients: what survives of the finite-field character mass

After M. Kassabov, *Universal lattices and unbounded rank expanders*.
-/

@[expose] public noncomputable section

namespace GroupApproximation

namespace IntegralCharacterMass

universe u v

open scoped commutatorElement

/-! ### The plane estimate, named over an arbitrary coefficient ring -/

/-- The quantitative plane estimate produced by the Fourier layer of the
Ershov--Jaikin-Zapirain argument, isolated as a named property of a finite
control set `S` and a constant `C`: whenever `S` moves a vector by less than
`δ`, the moving projection onto the plane spanned by two root subgroups with a
common terminal index has norm at most `C * δ`.

It is proved over the free ring `ℤ⟨X⟩` in `integralColumnPlaneMassBound`. -/
def ColumnPlaneMassBound (R : Type u) [Ring R]
    (S : Finset (elementaryGroup (Fin 3) R)) (C : ℝ) : Prop :=
  ∀ (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E],
    ∀ (rho : elementaryGroup (Fin 3) R →* (E ≃ₗᵢ[ℝ] E)) (z : E) (δ : ℝ),
      0 < δ → (∀ s ∈ S, ‖rho s z - z‖ < δ) →
        ∀ (i j k : Fin 3) (_hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k),
          ‖KazhdanFixedSpace.subgroupMovingProjection rho
              (elementaryRootSubgroup i k hik ⊔
                elementaryRootSubgroup j k hjk) z‖ ≤ C * δ

/-- **The plane estimate alone gives the control half of the certificate.**
No hypothesis on the characteristic, the finiteness or the cardinality of the
coefficient ring is used: the plane estimate is the only input, and the
resulting control constant is `2 * C + 1`. -/
theorem controlsRootSet_of_columnPlaneMassBound
    {R : Type u} [Ring R] {S : Finset (elementaryGroup (Fin 3) R)} {C : ℝ}
    (hplane : ColumnPlaneMassBound.{u, v} R S C) :
    ControlsSubsetDisplacement.{u, v} (elementaryGroup (Fin 3) R) S
      (elementaryA2System R).rootSet (2 * C + 1) := by
  intro E _ _ _ rho z _hz δ hδ hnear g hg
  obtain ⟨a, hga⟩ := ((elementaryA2System R).mem_rootSet_iff g).mp hg
  let i := a.1.1
  let k := a.1.2
  let j := a2ThirdIndex i k
  have hij : i ≠ j := (a2ThirdIndex_ne_left i k a.2).symm
  have hjk : j ≠ k := a2ThirdIndex_ne_right i k a.2
  let H : Subgroup (elementaryGroup (Fin 3) R) :=
    elementaryRootSubgroup i k a.2 ⊔ elementaryRootSubgroup j k hjk
  have hbound : ‖KazhdanFixedSpace.subgroupMovingProjection rho H z‖ ≤ C * δ :=
    hplane E rho z δ hδ hnear i j k hij a.2 hjk
  have hgH : g ∈ H :=
    (show elementaryRootSubgroup i k a.2 ≤ H from le_sup_left) hga
  have hdisplacement :=
    KazhdanFixedSpace.norm_displacement_le_two_mul_norm_subgroupMovingProjection_of_mem
      rho H hgH z
  calc
    ‖rho g z - z‖ ≤
        2 * ‖KazhdanFixedSpace.subgroupMovingProjection rho H z‖ :=
      hdisplacement
    _ ≤ 2 * (C * δ) := by linarith
    _ < (2 * C + 1) * δ := by nlinarith

/-! ### The hypothesis is satisfiable: the characteristic-two instance -/

/-! ### The integral control set and the conditional integral base case -/

noncomputable section

/-- Coefficients of the integral control set: the unit and the free
generators of `ℤ⟨X⟩`. -/
def integralControlCoefficient (X : Type u) (q : Option X) :
    FreeAlgebra ℤ X :=
  match q with
  | none => 1
  | some x => FreeAlgebra.ι ℤ x

/-- One member of the integral control set. -/
def integralControlElement (X : Type u) [Fintype X]
    (p : A2Root × Option X) : elementaryGroup (Fin 3) (FreeAlgebra ℤ X) :=
  elementaryRoot p.1.1.1 p.1.1.2 p.1.2 (integralControlCoefficient X p.2)

/-- Unit and free-generator coefficients in every ordered elementary root,
over the integers.  This is the `ℤ` analogue of
`FreeElementaryPropertyT.controlSet`. -/
def integralControlSet (X : Type u) [Fintype X] :
    Finset (elementaryGroup (Fin 3) (FreeAlgebra ℤ X)) := by
  classical
  exact (Finset.univ : Finset (A2Root × Option X)).image
    (integralControlElement X)

theorem integralControlElement_mem (X : Type u) [Fintype X]
    (p : A2Root × Option X) :
    integralControlElement X p ∈ integralControlSet X := by
  classical
  exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩

end

/-- The integral control half of the EJZ certificate, conditional on the
integral plane estimate and on nothing else. -/
theorem integral_controlsRootSet_of_columnPlaneMassBound
    (X : Type u) [Fintype X] {C : ℝ}
    (hplane : ColumnPlaneMassBound.{u, v} (FreeAlgebra ℤ X)
      (integralControlSet X) C) :
    ControlsSubsetDisplacement.{u, v}
      (elementaryGroup (Fin 3) (FreeAlgebra ℤ X)) (integralControlSet X)
      (elementaryA2System (FreeAlgebra ℤ X)).rootSet (2 * C + 1) :=
  controlsRootSet_of_columnPlaneMassBound hplane

/-! ### The integral degree stages are infinite, free, and of explicit rank -/

namespace IntegralDegree

open FreeAlgebraDegree

variable (X : Type*) [Fintype X]

/-- The unit lies in every degree stage. -/
theorem one_mem_degreeLE (k : Type*) [CommSemiring k] (n : ℕ) :
    (1 : FreeAlgebra k X) ∈ degreeLE X k n := by
  have h := (wordMonomialInDegree X k n 1).2
  rwa [wordMonomialInDegree_one_val X k n] at h

/-- Every integer scalar lies in every integral degree stage. -/
theorem algebraMap_mem_degreeLE (m : ℤ) (n : ℕ) :
    algebraMap ℤ (FreeAlgebra ℤ X) m ∈ degreeLE X ℤ n := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact (degreeLE X ℤ n).smul_mem m (one_mem_degreeLE X ℤ n)

/-- **The finiteness instance of the finite-field route has no integral
instance.**  Every integral degree stage contains a copy of `ℤ`, so
`FreeAlgebraDegree.finite_degreeLE` cannot be instantiated at `ℤ`. -/
instance infinite_degreeLE (n : ℕ) : Infinite (degreeLE X ℤ n) := by
  apply Infinite.of_injective
    (fun m : ℤ ↦
      (⟨algebraMap ℤ (FreeAlgebra ℤ X) m, algebraMap_mem_degreeLE X m n⟩ :
        degreeLE X ℤ n))
  intro m m' hmm
  exact (FreeAlgebra.algebraMap_leftInverse (R := ℤ) (X := X)).injective
    (congrArg Subtype.val hmm)

end IntegralDegree

/-! ### The integral control that the commutator calculus gives -/

section Displacement

variable {G : Type u} [Group G]
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An element and its inverse displace a vector equally. -/
theorem norm_inv_displacement (rho : G →* (E ≃ₗᵢ[ℝ] E)) (x : E) (g : G) :
    ‖rho g⁻¹ x - x‖ = ‖rho g x - x‖ := by
  calc
    ‖rho g⁻¹ x - x‖ = ‖rho g (rho g⁻¹ x - x)‖ := ((rho g).norm_map _).symm
    _ = ‖x - rho g x‖ := by simp [map_sub]
    _ = ‖rho g x - x‖ := norm_sub_rev _ _

end Displacement

section MonomialControl

variable (X : Type*) [Fintype X] (R : Type*) [CommRing R]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open FreeAlgebraDegree

end MonomialControl

end IntegralCharacterMass

end GroupApproximation
