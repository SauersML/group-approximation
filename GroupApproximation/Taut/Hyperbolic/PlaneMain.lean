import GroupApproximation.Taut.Frame.PlaneStatement
import GroupApproximation.Taut.Hyperbolic.Plane

set_option autoImplicit false

/-!
# Cocompact lattices of the Cayley hyperbolic plane are hyperbolic groups

`IsPlaneLattice Γ` says that `Γ` acts on the Cayley hyperbolic plane by isometries that preserve the
orientation, freely, properly and with compact quotient. Then `Γ` is a hyperbolic group. This is a
case of a theorem of M. Gromov. The proof needs neither the orientation nor that the action is free.
-/

namespace GroupApproximation.Taut.Plane

open Cayley.Octo

universe u

variable [MeasurableSpace Tangent] [BorelSpace Tangent]

/-- **A cocompact lattice of the Cayley hyperbolic plane is a hyperbolic group.** -/
theorem planeHyperbolicStatement : PlaneHyperbolicStatement.{u} := by
  intro Γ _ _ hΓ
  haveI : Nontrivial Tangent := Module.nontrivial_of_finrank_pos (R := ℝ) (by
    rw [finrank_tangent]
    norm_num)
  exact Model.isHyperbolicGroup_of_isUniformAction (M := cayleyModel) hΓ.dist_eq hΓ.uniform

end GroupApproximation.Taut.Plane
