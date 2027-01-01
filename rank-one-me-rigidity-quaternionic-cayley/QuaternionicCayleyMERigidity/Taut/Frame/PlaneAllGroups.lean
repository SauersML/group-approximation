/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Boundary.PlaneHyp
public import QuaternionicCayleyMERigidity.Taut.Couplings.Haar
public import QuaternionicCayleyMERigidity.Taut.Couplings.Nonergodic
public import QuaternionicCayleyMERigidity.Taut.Frame.PlaneICC
public import QuaternionicCayleyMERigidity.Taut.Frame.PlaneStatement

/-!
# From the couplings of one lattice to the isometry group of the Cayley hyperbolic plane

Let `Γ` be a torsion-free cocompact lattice of the Cayley hyperbolic plane with Kazhdan's property
(T), and let `CayleyIsom` be the isometry group of the plane. `IsPlaneLattice.toIsom` is the embedding
of `Γ` in this group. Its image is a lattice, and the isometry group is strongly ICC relative to it.

`PlaneTheoremTwo`, the theorem on the ergodic couplings of `Γ` with itself, is a hypothesis in this
file. What follows from it:

* `planeIsTaut_of_theoremTwo`: the isometry group is taut, that is, every coupling of it with itself has
  exactly one equivariant map to it, up to null sets.
* `planeAllGroups_of_theoremTwo`: every countable group that is measure equivalent to a lattice in the
  isometry group has a homomorphism to it with finite kernel whose image is a lattice.
* `planeAllGroups_self_of_theoremTwo`: in particular every countable group that is measure equivalent
  to `Γ`.

As for the quaternions, the way to these statements is Proposition 2.9 and Theorem 2.1 of U. Bader,
A. Furman and R. Sauer, *Integrable measure equivalence and rigidity of hyperbolic lattices*, Invent.
Math. 194 (2013), arXiv:1006.5193, here `Couplings.wholeGroupStatement` and
`Couplings.rigidityStatement`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace QuaternionicCayleyMERigidity.Lib.Taut.Plane

open Cayley.Octo

/-- The isometry group of the Cayley hyperbolic plane, with the topology of pointwise convergence. -/
abbrev CayleyIsom : Type := cayleyModel.Isom

instance : Nontrivial Octonion := ⟨⟨cayleyModel.one, 0, fun h => by
  have h1 := cayleyModel.norm_one
  rw [h, norm_zero] at h1
  exact zero_ne_one h1⟩⟩

namespace IsPlaneLattice

variable [MeasurableSpace Tangent] [BorelSpace Tangent] {Γ : Type*} [Group Γ]
  [MulAction Γ Tangent] (hΓ : IsPlaneLattice Γ)

/-- The embedding of a lattice of the plane in the isometry group. -/
noncomputable def toIsom : Γ →* CayleyIsom := Model.isomHom (M := cayleyModel) hΓ.dist_eq

theorem toIsom_injective : Function.Injective hΓ.toIsom := by
  refine (injective_iff_map_eq_one _).2 fun g hg => hΓ.uniform.free g (0 : Tangent) ?_
  exact congrArg (fun k : CayleyIsom => Model.act k 0) hg

theorem isLattice_and_stronglyICC : Countable Γ ∧
    (∀ (μ : Measure CayleyIsom) [μ.IsHaarMeasure], Couplings.IsLattice μ hΓ.toIsom.range) ∧
      Couplings.StronglyICC hΓ.toIsom := by
  letI : MulAction Γ cayleyModel.Point := MulAction.compHom cayleyModel.Point hΓ.toIsom
  haveI : IsIsometricSMul Γ cayleyModel.Point := ⟨fun g => (hΓ.toIsom g).isometry⟩
  have ha : IsUniformAction Γ cayleyModel.Point :=
    Model.isUniformAction_point (M := cayleyModel) hΓ.dist_eq hΓ.uniform
  haveI : Countable Γ := countable_of_isUniformAction ha
  have h : IsomGroup.isomHom Γ cayleyModel.Point = hΓ.toIsom :=
    MonoidHom.ext fun g => IsometryEquiv.ext fun y => rfl
  rw [← h]
  exact ⟨inferInstance, fun μ _ => IsomGroup.isLattice_range ha μ, Model.stronglyICC_isomHom ha⟩

/-- A coupling that is given by isometries has an equivariant map to the isometry group. -/
theorem exists_isTautening {Ω : Type*} [MeasurableSpace Ω] [MulAction (Γ × Γ) Ω] {m : Measure Ω}
    (h : IsGivenByPlaneIsometries Γ m) :
    ∃ Φ : Ω → CayleyIsom, Couplings.IsTautening hΓ.toIsom m Φ := by
  letI : MulAction Γ cayleyModel.Point := MulAction.compHom cayleyModel.Point hΓ.toIsom
  haveI : IsIsometricSMul Γ cayleyModel.Point := ⟨fun g => (hΓ.toIsom g).isometry⟩
  have h1 : IsomGroup.isomHom Γ cayleyModel.Point = hΓ.toIsom :=
    MonoidHom.ext fun g => IsometryEquiv.ext fun y => rfl
  obtain ⟨Θ, hΘm, hΘ, hΘe⟩ := h
  have h2 : IsGivenByIsometries Γ Γ cayleyModel.Point m := by
    refine ⟨fun ω => ⟨Equiv.ofBijective (α := cayleyModel.Point) (β := cayleyModel.Point) (Θ ω)
      (hΘ ω).1, isometry_iff_dist_eq.2 (hΘ ω).2⟩, fun y => ?_, fun a b => ?_⟩
    · exact cayleyModel.chart.symm.continuous.measurable.comp (hΘm y)
    · filter_upwards [hΘe a b] with ω hω y
      exact hω y
  rw [← h1]
  exact IsomGroup.exists_isTautening h2

end IsPlaneLattice

section Lattice

variable [MeasurableSpace Tangent] [BorelSpace Tangent] {Γ : Type} [Group Γ] [MulAction Γ Tangent]

/-- **The isometry group of the Cayley hyperbolic plane is taut**, if it has a torsion-free cocompact
lattice with property (T). -/
theorem planeIsTaut_of_theoremTwo (h2 : PlaneTheoremTwo.{0, 0}) (hΓ : IsPlaneLattice Γ)
    (hT : HasKazhdanPropertyT.{0, 0} Γ) (μ : Measure CayleyIsom) [μ.IsHaarMeasure] :
    Couplings.IsTaut μ := by
  obtain ⟨hc, hL, hicc⟩ := hΓ.isLattice_and_stronglyICC
  haveI : μ.IsMulRightInvariant := cayleyModel.isMulRightInvariant_isom μ
  exact Couplings.wholeGroupStatement Γ CayleyIsom μ hΓ.toIsom hΓ.toIsom_injective (hL μ) hicc
    fun Ω _ _ _ m hm he => hΓ.exists_isTautening (h2 Γ hΓ hT Ω m hm he)

/-- **All groups that are measure equivalent to a lattice.** Every countable group that is measure
equivalent to a lattice in the isometry group has a homomorphism to it with finite kernel whose image
is a lattice, if the plane has a torsion-free cocompact lattice `Γ` with property (T). -/
theorem planeAllGroups_of_theoremTwo (h2 : PlaneTheoremTwo.{0, 0}) (hΓ : IsPlaneLattice Γ)
    (hT : HasKazhdanPropertyT.{0, 0} Γ) (μ : Measure CayleyIsom) [μ.IsHaarMeasure]
    (Λ : Type) [Group Λ] [Countable Λ] (Γ' : Subgroup CayleyIsom) (hΓ' : Couplings.IsLattice μ Γ')
    (h : MeasureEquivalent Λ Γ') :
    ∃ ρ : Λ →* CayleyIsom, Finite ρ.ker ∧ Couplings.IsLattice μ ρ.range := by
  obtain ⟨hc, hL, hicc⟩ := hΓ.isLattice_and_stronglyICC
  haveI : μ.IsMulRightInvariant := cayleyModel.isMulRightInvariant_isom μ
  exact Couplings.rigidityStatement Γ CayleyIsom Λ μ hΓ.toIsom hΓ.toIsom_injective (hL μ) hicc
    (fun Ω _ _ _ m hm he => hΓ.exists_isTautening (h2 Γ hΓ hT Ω m hm he)) Γ' hΓ' h

/-- In particular, if `Γ` has property (T), every countable group that is measure equivalent to `Γ`
itself has a homomorphism to the isometry group with finite kernel whose image is a lattice. -/
theorem planeAllGroups_self_of_theoremTwo (h2 : PlaneTheoremTwo.{0, 0}) (hΓ : IsPlaneLattice Γ)
    (hT : HasKazhdanPropertyT.{0, 0} Γ) (μ : Measure CayleyIsom) [μ.IsHaarMeasure]
    (Λ : Type) [Group Λ] [Countable Λ] (h : MeasureEquivalent Λ Γ) :
    ∃ ρ : Λ →* CayleyIsom, Finite ρ.ker ∧ Couplings.IsLattice μ ρ.range :=
  planeAllGroups_of_theoremTwo h2 hΓ hT μ Λ _ (hΓ.isLattice_and_stronglyICC.2.1 μ)
    (h.congr_right (MonoidHom.ofInjective hΓ.toIsom_injective))

end Lattice

end QuaternionicCayleyMERigidity.Lib.Taut.Plane
