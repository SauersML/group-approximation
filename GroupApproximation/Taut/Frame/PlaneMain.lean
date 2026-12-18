import GroupApproximation.Taut.Frame.PlaneAllGroups
import GroupApproximation.Taut.Hyperbolic.PlaneMain
import GroupApproximation.Taut.Integrable.Final
import GroupApproximation.Taut.Quotient.Plane
import GroupApproximation.Taut.Simplex.Plane

/-!
# Lattices of the Cayley hyperbolic plane: all couplings and all measure equivalent groups

Two premises of theorems in this file are not proved here:

* `HasKazhdanPropertyT Γ`: the lattice `Γ` has property (T). `planeTheoremTwo`, `planeAllGroups`,
  `planeAllGroups_self` and `planeIsTaut` have this premise.
* `IsPlaneLattice Γ` for some `Γ`: the plane has a torsion-free cocompact lattice `Γ` that preserves the
  orientation. `planeAllGroups` and `planeIsTaut` have the premise that there is such a `Γ`, and that it
  has property (T).

`planeTheoremOne`, on integrable ergodic couplings, holds for every such `Γ` without a further premise.

Let `Γ` be a torsion-free cocompact lattice of the Cayley hyperbolic plane that preserves the
orientation.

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

Property (T) of `Γ` always holds, because the group `F₄(-20)` has it (B. Kostant) and lattices inherit
it (D. Kazhdan). That there is such a `Γ` is a theorem of A. Borel (1963). That `Γ` preserves the
orientation is a condition too, though every isometry of the plane does, since the isometry group is
connected. No other theorem of the literature is a hypothesis.

The way from `planeTheoremTwo` to `planeAllGroups` is Theorem 2.1 of U. Bader, A. Furman and
R. Sauer (arXiv:1006.5193).
-/

set_option autoImplicit false

open MeasureTheory

namespace GroupApproximation.Taut.Plane

open Cayley.Octo

universe u v

variable [MeasurableSpace Tangent] [BorelSpace Tangent]

/-- Lemma 5 for the plane. -/
theorem planeIntegrableStatement : PlaneIntegrableStatement.{u, v} :=
  fun _ _ _ hΓ _ _ _ _ _ hc hi i _ hD => Simplex.exists_integrable_family_cayley hΓ.dist_eq
    hΓ.uniform hc hi i hD.measurableSet hD.isCompact_closure

/-- **Theorem 1 for the Cayley hyperbolic plane.** Every integrable ergodic coupling with itself of
a torsion-free cocompact lattice that preserves the orientation is given by isometries. -/
theorem planeTheoremOne : PlaneTheoremOne.{u, v} :=
  planeTheoremOne_of_pieces planeBoundaryStatement.{u, v} planeDegreeStatement.{u, v}
    planeIntegrableStatement.{u, v}

/-- **Theorem 2 for the Cayley hyperbolic plane.** Every ergodic coupling with itself of a torsion-free
cocompact lattice that preserves the orientation and has property (T) is given by isometries. -/
theorem planeTheoremTwo : PlaneTheoremTwo.{u, v} :=
  planeTheoremTwo_of_pieces planeTheoremOne.{u, v} planeHyperbolicStatement.{u}
    Integrable.kazhdanStatement.{u, v}

variable {Γ : Type} [Group Γ] [MulAction Γ Tangent]

/-- **All groups that are measure equivalent to a lattice.** Every countable group that is measure
equivalent to a lattice in the isometry group of the Cayley hyperbolic plane is a lattice in it, up to
a finite kernel, if the plane has a torsion-free cocompact lattice `Γ` that preserves the orientation
and has property (T). The lattice `Γ` occurs only in the hypotheses. -/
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
lattice `Γ` that preserves the orientation and has property (T). -/
theorem planeIsTaut (hΓ : IsPlaneLattice Γ) (hT : HasKazhdanPropertyT.{0, 0} Γ)
    (μ : Measure CayleyIsom) [μ.IsHaarMeasure] : Couplings.IsTaut μ :=
  planeIsTaut_of_theoremTwo planeTheoremTwo hΓ hT μ

end GroupApproximation.Taut.Plane
