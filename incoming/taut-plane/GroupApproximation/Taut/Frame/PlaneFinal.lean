import GroupApproximation.Taut.Kazhdan.PlaneMain
import GroupApproximation.Taut.Plane.Lattice

set_option autoImplicit false

/-!
# The isometry group of the Cayley hyperbolic plane is taut

The theorems of `Kazhdan.PlaneMain` have one torsion-free cocompact lattice of the plane as a
premise. `Plane.Lattice` constructs one. So nothing is left to assume.

* `exists_planeLattice`: the Cayley hyperbolic plane has a torsion-free cocompact lattice.
* `exists_planeLattice_kazhdan`: it has one with Kazhdan's property (T).
* `cayleyIsom_couplings`: every ergodic coupling with itself of a torsion-free cocompact lattice of
  the plane is given by isometries.
* `cayleyIsom_isTaut`: the isometry group of the plane is taut, that is, each of its couplings with
  itself has exactly one equivariant map to it, up to null sets.
* `cayleyIsom_allGroups`: every countable group that is measure equivalent to a lattice in the
  isometry group has a homomorphism to that group with finite kernel whose image is a lattice.
* `cayleyIsom_allGroups_self`: in particular every countable group that is measure equivalent to a
  torsion-free cocompact lattice of the plane.

That there are such lattices is a theorem of A. Borel (Compact Clifford-Klein forms of symmetric
spaces, Topology 2, 1963). Property (T) of the isometry group is due to B. Kostant, and that
lattices inherit it to D. Kazhdan. The way from the couplings of one lattice to all measure
equivalent groups is Theorem 2.1 of U. Bader, A. Furman and R. Sauer (arXiv:1006.5193).

The isometry group is the exceptional group `F₄(-20)`. That is neither proved nor used here.
-/

open MeasureTheory

namespace GroupApproximation.Taut.Plane

open Cayley.Octo

universe v

/-- **The Cayley hyperbolic plane has a torsion-free cocompact lattice.** -/
theorem exists_planeLattice [MeasurableSpace Tangent] [BorelSpace Tangent] :
    ∃ (Γ : Type) (_ : Group Γ) (_ : MulAction Γ Tangent), IsPlaneLattice Γ := by
  obtain ⟨Γ, _, _, hdist, hunif⟩ := Herm.exists_uniformAction
  exact ⟨Γ, inferInstance, inferInstance, hdist, hunif⟩

/-- The Cayley hyperbolic plane has a torsion-free cocompact lattice with property (T). -/
theorem exists_planeLattice_kazhdan [MeasurableSpace Tangent] [BorelSpace Tangent] :
    ∃ (Γ : Type) (_ : Group Γ) (_ : MulAction Γ Tangent),
      IsPlaneLattice Γ ∧ HasKazhdanPropertyT.{0, 0} Γ := by
  obtain ⟨Γ, _, _, hΓ⟩ := exists_planeLattice
  exact ⟨Γ, inferInstance, inferInstance, hΓ, Kazhdan.hasKazhdanPropertyT_of_isPlaneLattice hΓ⟩

/-- **Every ergodic coupling with itself** of a torsion-free cocompact lattice of the Cayley
hyperbolic plane is given by isometries of the plane. -/
theorem cayleyIsom_couplings [MeasurableSpace Tangent] [BorelSpace Tangent] {Γ : Type} [Group Γ]
    [MulAction Γ Tangent] (hΓ : IsPlaneLattice Γ) {Ω : Type v} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MulAction (Γ × Γ) Ω] (m : Measure Ω) (hm : IsCoupling Γ Γ m)
    (he : IsErgodic Γ Γ m) : IsGivenByPlaneIsometries Γ m :=
  Kazhdan.planeTheoremTwo_of_isPlaneLattice hΓ Ω m hm he

/-- **The isometry group of the Cayley hyperbolic plane is taut.** -/
theorem cayleyIsom_isTaut (μ : Measure CayleyIsom) [μ.IsHaarMeasure] : Couplings.IsTaut μ := by
  letI : MeasurableSpace Tangent := borel Tangent
  haveI : BorelSpace Tangent := ⟨rfl⟩
  obtain ⟨Γ, _, _, hΓ⟩ := exists_planeLattice
  exact Kazhdan.planeIsTaut_of_isPlaneLattice hΓ μ

/-- **All countable groups that are measure equivalent to a lattice** in the isometry group of the
Cayley hyperbolic plane are lattices in it, up to a finite kernel. -/
theorem cayleyIsom_allGroups (μ : Measure CayleyIsom) [μ.IsHaarMeasure] (Λ : Type) [Group Λ]
    [Countable Λ] (Γ : Subgroup CayleyIsom) (hΓ : Couplings.IsLattice μ Γ)
    (h : MeasureEquivalent Λ Γ) :
    ∃ ρ : Λ →* CayleyIsom, Finite ρ.ker ∧ Couplings.IsLattice μ ρ.range := by
  letI : MeasurableSpace Tangent := borel Tangent
  haveI : BorelSpace Tangent := ⟨rfl⟩
  obtain ⟨Δ, _, _, hΔ⟩ := exists_planeLattice
  exact Kazhdan.planeAllGroups_of_isPlaneLattice hΔ μ Λ Γ hΓ h

/-- Every countable group that is measure equivalent to a torsion-free cocompact lattice of the
Cayley hyperbolic plane is a lattice in the isometry group, up to a finite kernel. -/
theorem cayleyIsom_allGroups_self [MeasurableSpace Tangent] [BorelSpace Tangent] {Γ : Type}
    [Group Γ] [MulAction Γ Tangent] (hΓ : IsPlaneLattice Γ) (μ : Measure CayleyIsom)
    [μ.IsHaarMeasure] (Λ : Type) [Group Λ] [Countable Λ] (h : MeasureEquivalent Λ Γ) :
    ∃ ρ : Λ →* CayleyIsom, Finite ρ.ker ∧ Couplings.IsLattice μ ρ.range :=
  planeAllGroups_self hΓ (Kazhdan.hasKazhdanPropertyT_of_isPlaneLattice hΓ) μ Λ h

end GroupApproximation.Taut.Plane
