import GroupApproximation.Taut.Boundary.PlaneHyp
import GroupApproximation.Taut.Frame.PlaneICC
import GroupApproximation.Taut.Frame.PlaneStatement

/-!
# All groups that are measure equivalent to a lattice of the Cayley hyperbolic plane

Let `Γ` be a torsion-free cocompact lattice of the Cayley hyperbolic plane with Kazhdan's property (T),
and let `G` be the isometry group of the plane. Then every countable group that is measure equivalent to
a lattice in `G` has a homomorphism to `G` with finite kernel whose image is a lattice
(`planeAllGroups_of_theoremTwo`), in particular every countable group that is measure equivalent to `Γ`
(`planeAllGroups_self_of_theoremTwo`).

As in `Frame/AllGroups.lean` two statements are hypotheses here: Theorem 2 on the ergodic couplings of
`Γ` with itself, `PlaneTheoremTwo`, and the theorem of U. Bader, A. Furman and R. Sauer
(arXiv:1006.5193, Theorem 2.1) that this is enough, `Couplings.RigidityStatement`.
-/

set_option autoImplicit false

open MeasureTheory

namespace GroupApproximation.Taut.Plane

open Cayley.Octo

/-- The isometry group of the Cayley hyperbolic plane, with the topology of pointwise convergence. -/
abbrev CayleyIsom : Type := cayleyModel.Isom

variable [MeasurableSpace Tangent] [BorelSpace Tangent]

/-- A coupling that is given by isometries of the chart is given by elements of the isometry group. -/
theorem IsGivenByPlaneIsometries.point {Γ : Type*} [Group Γ] [MulAction Γ Tangent]
    (hd : ∀ (g : Γ) (y z : Tangent), cayleyModel.dst (g • y) (g • z) = cayleyModel.dst y z)
    {Ω : Type*} [MeasurableSpace Ω] [MulAction (Γ × Γ) Ω] {m : Measure Ω}
    (h : IsGivenByPlaneIsometries Γ m) :
    letI := MulAction.compHom cayleyModel.Point (Model.isomHom (M := cayleyModel) hd)
    IsGivenByIsometries Γ Γ cayleyModel.Point m := by
  letI := MulAction.compHom cayleyModel.Point (Model.isomHom (M := cayleyModel) hd)
  obtain ⟨Θ, hΘm, hΘ, hΘe⟩ := h
  refine ⟨fun ω => ⟨Equiv.ofBijective (α := cayleyModel.Point) (β := cayleyModel.Point) (Θ ω)
    (hΘ ω).1, isometry_iff_dist_eq.2 (hΘ ω).2⟩, fun y => ?_, fun a b => ?_⟩
  · exact cayleyModel.chart.symm.continuous.measurable.comp (hΘm y)
  · filter_upwards [hΘe a b] with ω hω y
    exact hω y

section Lattice

variable {Γ : Type} [Group Γ] [MulAction Γ Tangent]

/-- **All groups that are measure equivalent to a lattice of the Cayley hyperbolic plane.** -/
theorem planeAllGroups_of_theoremTwo (h2 : PlaneTheoremTwo.{0, 0})
    (hR : Couplings.RigidityStatement.{0}) (hΓ : IsPlaneLattice Γ)
    (hT : HasKazhdanPropertyT.{0, 0} Γ) (μ : Measure CayleyIsom) [μ.IsHaarMeasure]
    (Λ : Type) [Group Λ] [Countable Λ] (Γ' : Subgroup CayleyIsom) (hΓ' : Couplings.IsLattice μ Γ')
    (h : MeasureEquivalent Λ Γ') :
    ∃ ρ : Λ →* CayleyIsom, Finite ρ.ker ∧ Couplings.IsLattice μ ρ.range := by
  letI : MulAction Γ cayleyModel.Point :=
    MulAction.compHom cayleyModel.Point (Model.isomHom (M := cayleyModel) hΓ.dist_eq)
  haveI : IsIsometricSMul Γ cayleyModel.Point :=
    ⟨fun g => (Model.isomHom (M := cayleyModel) hΓ.dist_eq g).isometry⟩
  have ha : IsUniformAction Γ cayleyModel.Point :=
    Model.isUniformAction_point (M := cayleyModel) hΓ.dist_eq hΓ.uniform
  haveI : Countable Γ := countable_of_isUniformAction ha
  haveI : μ.IsMulRightInvariant := cayleyModel.isMulRightInvariant_isom μ
  haveI : Nontrivial Octonion := ⟨⟨cayleyModel.one, 0, fun h0 => by
    have h1 := cayleyModel.norm_one
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1⟩⟩
  refine hR Γ CayleyIsom Λ μ (IsomGroup.isomHom Γ cayleyModel.Point)
    (IsomGroup.isomHom_injective ha) (IsomGroup.isLattice_range ha μ)
    (Model.stronglyICC_isomHom ha) ?_ Γ' hΓ' h
  intro Ω _ _ _ m hm he
  exact IsomGroup.exists_isTautening ((h2 Γ hΓ hT Ω m hm he).point hΓ.dist_eq)

/-- In particular, every countable group that is measure equivalent to `Γ` itself has a homomorphism
to the isometry group with finite kernel whose image is a lattice. -/
theorem planeAllGroups_self_of_theoremTwo (h2 : PlaneTheoremTwo.{0, 0})
    (hR : Couplings.RigidityStatement.{0}) (hΓ : IsPlaneLattice Γ)
    (hT : HasKazhdanPropertyT.{0, 0} Γ) (μ : Measure CayleyIsom) [μ.IsHaarMeasure]
    (Λ : Type) [Group Λ] [Countable Λ] (h : MeasureEquivalent Λ Γ) :
    ∃ ρ : Λ →* CayleyIsom, Finite ρ.ker ∧ Couplings.IsLattice μ ρ.range := by
  letI : MulAction Γ cayleyModel.Point :=
    MulAction.compHom cayleyModel.Point (Model.isomHom (M := cayleyModel) hΓ.dist_eq)
  haveI : IsIsometricSMul Γ cayleyModel.Point :=
    ⟨fun g => (Model.isomHom (M := cayleyModel) hΓ.dist_eq g).isometry⟩
  have ha : IsUniformAction Γ cayleyModel.Point :=
    Model.isUniformAction_point (M := cayleyModel) hΓ.dist_eq hΓ.uniform
  exact planeAllGroups_of_theoremTwo h2 hR hΓ hT μ Λ _ (IsomGroup.isLattice_range ha μ)
    (h.congr_right (MonoidHom.ofInjective (IsomGroup.isomHom_injective ha)))

end Lattice

end GroupApproximation.Taut.Plane
