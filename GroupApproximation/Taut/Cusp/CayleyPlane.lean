import GroupApproximation.Kazhdan.KazhdanFiniteGeneration
import GroupApproximation.Taut.Cusp.Fixed
import GroupApproximation.Taut.Cusp.PlaneNet
import GroupApproximation.Taut.Frame.PlaneFinal
import GroupApproximation.Taut.Lr.Instances

set_option autoImplicit false

/-!
# Fixed points on `L ^ r` for all lattices of the Cayley hyperbolic plane

`planeStatement`: every lattice in the isometry group of the Cayley hyperbolic plane has fixed
points for the affine actions on `L ^ r` that come from an action that preserves a σ-finite measure,
for `2 < r < (26 + 4 √33) / 3`. The lattice may have torsion, and its quotient need not be compact.

For the lattices with compact quotient this is `Lr.hasFixedLp_cayley`. There is such a lattice by a
theorem of A. Borel (1963), and the step to the other lattices is `fixedPointsLr_of_frame`. It needs
that the exponent is at most 22, and that the lattices are finitely generated, which follows from
property (T).
-/

open MeasureTheory

namespace GroupApproximation.Taut.Cusp

open Plane Cayley.Octo

/-- The quotient of the isometry group by a lattice of the plane is compact. -/
theorem exists_compact_of_isPlaneLattice [MeasurableSpace Tangent] [BorelSpace Tangent] {Δ : Type}
    [Group Δ] [MulAction Δ Tangent] (hΔ : IsPlaneLattice Δ) :
    ∃ L : Set CayleyIsom, IsCompact L ∧ ∀ g, ∃ γ ∈ hΔ.toIsom.range, γ * g ∈ L := by
  obtain ⟨K, hK, hcov⟩ := hΔ.uniform.cocompact
  obtain ⟨R, hR⟩ := hK.bddAbove_image (Model.continuous_dst (M := cayleyModel) 0).continuousOn
  refine ⟨_, Siegel.isCompact_setOf_dst (M := cayleyModel) R, fun g => ?_⟩
  obtain ⟨δ, hδ⟩ := hcov (Model.act g 0)
  refine ⟨hΔ.toIsom δ, ⟨δ, rfl⟩, ?_⟩
  change cayleyModel.dst (δ • Model.act g 0) 0 ≤ R
  rw [Model.dst_comm]
  exact hR ⟨_, hδ, rfl⟩

/-- **All lattices in the isometry group of the Cayley hyperbolic plane have fixed points on
`L ^ r`** for `2 < r < (26 + 4 √33) / 3`, for the affine actions that come from an action that
preserves a measure. -/
theorem planeStatement : Lr.PlaneStatement := by
  intro μ _
  letI : MeasurableSpace Tangent := borel Tangent
  haveI : BorelSpace Tangent := ⟨rfl⟩
  obtain ⟨Δ, _, _, hΔ⟩ := exists_planeLattice
  haveI := cayleyModel.isMulRightInvariant_isom μ
  have hL := hΔ.isLattice_and_stronglyICC.2.1 μ
  refine fixedPointsLr_of_frame (Siegel.hasDecay_plane μ) ?_ (fun Γ hΓ => ?_)
    (Siegel.rep cayleyModel) (Siegel.injective_rep cayleyModel) hL fun H _ _ _ r _ hr hrr =>
      Lr.hasFixedLp_cayley hL.discrete (exists_compact_of_isPlaneLattice hΔ) H hr hrr
  · have h1 : √33 ≤ 6 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have h2 : ((22 : ℕ) : ℝ) = 22 := by norm_num
    rw [h2]
    linarith
  · exact KazhdanFiniteGeneration.fg_of_hasKazhdanPropertyT Γ
      (Kazhdan.hasKazhdanPropertyT_of_isLattice_cayleyIsom μ hΓ)

end GroupApproximation.Taut.Cusp
