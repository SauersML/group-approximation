/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Frame.PlaneStatement
public import QuaternionicCayleyMERigidity.Taut.Hyperbolic.Plane

set_option autoImplicit false

/-!
# Cocompact lattices of the Cayley hyperbolic plane are hyperbolic groups

`IsPlaneLattice Γ` says that `Γ` acts on the Cayley hyperbolic plane by isometries, freely, properly
and with compact quotient. Then `Γ` is a hyperbolic group. This is a case of a theorem of
M. Gromov. The proof does not need that the action is free.
-/

@[expose] public section

namespace QuaternionicCayleyMERigidity.Lib.Taut.Plane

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

end QuaternionicCayleyMERigidity.Lib.Taut.Plane
