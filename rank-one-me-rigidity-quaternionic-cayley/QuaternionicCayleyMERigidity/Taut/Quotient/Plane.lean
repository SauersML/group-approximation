/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Frame.PlaneStatement
public import QuaternionicCayleyMERigidity.Taut.Quotient.Hyp
public import QuaternionicCayleyMERigidity.Taut.Quotient.PlanePotential

set_option autoImplicit false

/-!
# The degree of an equivariant family of maps of the Cayley hyperbolic plane

`planeDegreeStatement` is `PlaneDegreeStatement`: let `Γ` act on the Cayley hyperbolic plane by
isometries, freely, properly and with compact quotient, and let `Q ω` be locally Lipschitz maps of
the plane, equivariant for an ergodic coupling of `Γ` with itself, whose minors of order 15 and 16
are integrable. Then `Q` has a degree, one integer.

The proof is `exists_hasDegree_of_action`, the theorem for a group that acts in a chart. It needs
that the action keeps the metric, the orientation and the volume
(`frameAction_of_isPlaneLattice`), and a smooth function with compact sublevel sets and bounded
gradient (`Model.exists_potential`).
-/

@[expose] public section

open MeasureTheory Module

namespace QuaternionicCayleyMERigidity.Lib.Taut.Plane

open Deform Cayley.Octo QuaternionicCayleyMERigidity.Lib.Taut.Quotient

universe u v

variable [MeasurableSpace Tangent] [BorelSpace Tangent]

/-- A lattice of the plane acts by maps that keep the metric, the orientation and the volume. -/
theorem frameAction_of_isPlaneLattice {Γ : Type*} [Group Γ] [MulAction Γ Tangent]
    (h : IsPlaneLattice Γ) : FrameAction (volume : Measure Tangent) cayleyPlane.L Γ where
  differentiable g := (Model.contDiff_of_dst (M := cayleyModel) (f := fun y : Tangent => g • y)
    (h.dist_eq g)).differentiable one_ne_zero
  norm_eq g := Model.norm_frameDeriv (M := cayleyModel) (f := fun y : Tangent => g • y)
    (h.dist_eq g)
  det_eq_one g y := Model.det_frameDeriv_eq_one (M := cayleyModel) (f := fun y : Tangent => g • y)
    (h.dist_eq g) (h.orientation g y)
  measurePreserving g := Model.measurePreserving_of_dst (M := cayleyModel)
    (f := fun y : Tangent => g • y) (h.dist_eq g) (MulAction.bijective g)
  finite A hA := h.uniform.finite_inter A A hA hA

/-- **Lemma 4 for the plane.** An equivariant family of maps whose minors of order 15 and 16 are
integrable has a degree. -/
theorem planeDegreeStatement : PlaneDegreeStatement.{u, v} := by
  intro Γ _ _ hΓ Ω _ _ _ m hc he X D hX hD i j Q hQ hQL hQe hint
  haveI : ProperSpace Tangent := FiniteDimensional.proper ℝ Tangent
  haveI : Countable Γ := countable_of_isUniformAction hΓ.uniform
  haveI : SigmaFinite m := hc.sigmaFinite
  haveI : MeasurableConstSMul (Γ × Γ) Ω := hc.measurableConstSMul
  haveI : ErgodicSMul (Γ × Γ) Ω m := he.ergodicSMul hc
  have hk : finrank ℝ Tangent = 15 + 1 := finrank_tangent
  obtain ⟨ρ, hρ, hρc, hρL⟩ := cayleyModel.exists_potential
  exact exists_hasDegree_of_action (μ := volume) (Q := Q) (φ := side i) (ψ := side j)
    cayleyPlane.L_cont cayleyPlane.L_det hk hρ hρc (C₀ := 2) hρL (frameAction_of_isPlaneLattice hΓ)
    (surjective_side i) (surjective_side j) (isFundamentalDomain_side (hX i))
    (isFundamentalDomain_side (hX j)) (hX j).measure_ne_top
    (IsFundamentalDomain.mk' hD.measurableSet.nullMeasurableSet hD.existsUnique)
    hD.isCompact_closure hQ hQL hQe fun r hr => hint r (by omega)

end QuaternionicCayleyMERigidity.Lib.Taut.Plane
