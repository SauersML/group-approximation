/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Frame.PlaneAllGroups
public import QuaternionicCayleyMERigidity.Taut.Hyperbolic.PlaneMain
public import QuaternionicCayleyMERigidity.Taut.Integrable.Final
public import QuaternionicCayleyMERigidity.Taut.Quotient.Plane
public import QuaternionicCayleyMERigidity.Taut.Simplex.Plane

/-!
# Lattices of the Cayley hyperbolic plane: all couplings and all measure equivalent groups

Two premises of theorems in this file are proved in later files, which import this one.
`Frame/PlaneFinal` has `planeAllGroups` and `planeIsTaut` without any premise, as
`cayleyIsom_allGroups` and `cayleyIsom_isTaut`. The two premises are:

* `HasKazhdanPropertyT Γ`: the lattice `Γ` has property (T). `planeTheoremTwo`, `planeAllGroups`,
  `planeAllGroups_self` and `planeIsTaut` have this premise. It holds for every such `Γ`. This is
  `hasKazhdanPropertyT_of_isPlaneLattice` in `Taut/Kazhdan/PlaneMain`, which also states
  `planeTheoremTwo`, `planeAllGroups` and `planeIsTaut` without this premise.
* `IsPlaneLattice Γ` for some `Γ`: the plane has a torsion-free cocompact lattice `Γ`.
  `planeAllGroups` and `planeIsTaut` have the premise that there is such a `Γ`, and that it has
  property (T). There is one: this is `exists_planeLattice` in `Frame/PlaneFinal`.

`planeTheoremOne`, on integrable ergodic couplings, holds for every such `Γ` without a further premise.

Let `Γ` be a torsion-free cocompact lattice of the Cayley hyperbolic plane.

* `planeTheoremOne`: every integrable ergodic coupling of `Γ` with itself is given by isometries of the
  plane.
* `planeTheoremTwo`: if `Γ` has Kazhdan's property (T), this holds for every ergodic coupling, and
  nothing is assumed on integrability.
* `planeAllGroups`: if there is such a `Γ` with property (T), every countable group that is measure
  equivalent to a lattice in the isometry group of the plane has a homomorphism to that group with
  finite kernel whose image is a lattice.
* `planeAllGroups_self`: in particular this holds for every countable group measure equivalent to `Γ`.
* `planeIsTaut`: if there is such a `Γ` with property (T), the isometry group of the plane is taut, that
  is, each of its couplings with itself has exactly one equivariant map to it, up to null sets.

That the group `F₄(-20)` has property (T) is due to B. Kostant, and that lattices inherit it to
D. Kazhdan. That there is such a `Γ` is a theorem of A. Borel (1963). No other theorem of the
literature is a hypothesis.

The way from `planeTheoremTwo` to `planeAllGroups` is Theorem 2.1 of U. Bader, A. Furman and
R. Sauer (arXiv:1006.5193).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace QuaternionicCayleyMERigidity.Lib.Taut.Plane

open Cayley.Octo

universe u v

variable [MeasurableSpace Tangent] [BorelSpace Tangent]

/-- Lemma 5 for the plane. -/
theorem planeIntegrableStatement : PlaneIntegrableStatement.{u, v} :=
  fun _ _ _ hΓ _ _ _ _ _ hc hi i _ hD => Simplex.exists_integrable_family_cayley hΓ.dist_eq
    hΓ.uniform hc hi i hD.measurableSet hD.isCompact_closure

/-- **Theorem 1 for the Cayley hyperbolic plane.** Every integrable ergodic coupling with itself of
a torsion-free cocompact lattice is given by isometries. -/
theorem planeTheoremOne : PlaneTheoremOne.{u, v} :=
  planeTheoremOne_of_pieces planeBoundaryStatement.{u, v} planeDegreeStatement.{u, v}
    planeIntegrableStatement.{u, v}

/-- **Theorem 2 for the Cayley hyperbolic plane.** Every ergodic coupling with itself of a torsion-free
cocompact lattice with property (T) is given by isometries. -/
theorem planeTheoremTwo : PlaneTheoremTwo.{u, v} :=
  planeTheoremTwo_of_pieces planeTheoremOne.{u, v} planeHyperbolicStatement.{u}
    Integrable.kazhdanStatement.{u, v}

variable {Γ : Type} [Group Γ] [MulAction Γ Tangent]

/-- **All groups that are measure equivalent to a lattice.** Every countable group that is measure
equivalent to a lattice in the isometry group of the Cayley hyperbolic plane is a lattice in it, up to
a finite kernel, if the plane has a torsion-free cocompact lattice `Γ` with property (T). The lattice
`Γ` occurs only in the hypotheses. -/
theorem planeAllGroups (hΓ : IsPlaneLattice Γ) (hT : HasKazhdanPropertyT.{0, 0} Γ)
    (μ : Measure CayleyIsom) [μ.IsHaarMeasure] (Λ : Type) [Group Λ] [Countable Λ]
    (Γ' : Subgroup CayleyIsom) (hΓ' : Couplings.IsLattice μ Γ') (h : MeasureEquivalent Λ Γ') :
    ∃ ρ : Λ →* CayleyIsom, Finite ρ.ker ∧ Couplings.IsLattice μ ρ.range :=
  planeAllGroups_of_theoremTwo planeTheoremTwo hΓ hT μ Λ Γ' hΓ' h

/-- **All groups that are measure equivalent to `Γ`.** If `Γ` has property (T), every countable group
that is measure equivalent to `Γ` is a lattice in the isometry group, up to a finite kernel. -/
theorem planeAllGroups_self (hΓ : IsPlaneLattice Γ) (hT : HasKazhdanPropertyT.{0, 0} Γ)
    (μ : Measure CayleyIsom) [μ.IsHaarMeasure] (Λ : Type) [Group Λ] [Countable Λ]
    (h : MeasureEquivalent Λ Γ) :
    ∃ ρ : Λ →* CayleyIsom, Finite ρ.ker ∧ Couplings.IsLattice μ ρ.range :=
  planeAllGroups_self_of_theoremTwo planeTheoremTwo hΓ hT μ Λ h

/-- **The isometry group of the Cayley hyperbolic plane is taut**, if it has a torsion-free cocompact
lattice `Γ` with property (T). -/
theorem planeIsTaut (hΓ : IsPlaneLattice Γ) (hT : HasKazhdanPropertyT.{0, 0} Γ)
    (μ : Measure CayleyIsom) [μ.IsHaarMeasure] : Couplings.IsTaut μ :=
  planeIsTaut_of_theoremTwo planeTheoremTwo hΓ hT μ

end QuaternionicCayleyMERigidity.Lib.Taut.Plane
