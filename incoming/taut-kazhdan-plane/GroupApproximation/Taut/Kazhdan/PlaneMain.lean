import GroupApproximation.Taut.Frame.PlaneMain
import GroupApproximation.Taut.Kazhdan.Cocompact
import GroupApproximation.Taut.Kazhdan.PlaneOrbit

set_option autoImplicit false

/-!
# Property (T) for the Cayley hyperbolic plane

The group of all isometries of the Cayley hyperbolic plane has Kazhdan's property (T), with a fixed
vector close to every vector that a certain compact set moves little (`kazhdan_cayleyIsom`). This
group is the exceptional group `F₄(-20)`; that fact is neither proved nor used here. So every
torsion-free cocompact lattice of the plane that preserves the orientation has property (T)
(`hasKazhdanPropertyT_of_isPlaneLattice`).

With this the theorems on such lattices no longer assume property (T): every ergodic coupling of a
lattice with itself is given by isometries (`planeTheoremTwo_of_isPlaneLattice`), the isometry group
is taut (`planeIsTaut_of_isPlaneLattice`), and a countable group that is measure equivalent to a
lattice in the isometry group is itself a lattice there, up to a finite kernel
(`planeAllGroups_of_isPlaneLattice`). The last two take one torsion-free cocompact lattice of the
plane that preserves the orientation as a premise. That there is a torsion-free cocompact lattice is
a theorem of A. Borel (1963), and it preserves the orientation because the isometry group is
connected. Neither is proved here.

Property (T) of this group is due to B. Kostant, and that lattices inherit it to D. Kazhdan. The
proof by a formula for second derivatives follows N. Mok (1995) and P. Pansu (1998); the formula for
the Cayley plane is credited to K. Corlette.
-/

open MeasureTheory Topology
open scoped RealInnerProductSpace

namespace GroupApproximation.Taut.Kazhdan

open Plane Cayley.Octo

universe v w

/-! ### The kernel of the Cayley plane, with nine operators -/

theorem fits_gen {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ Octonion) :
    Fits cayleyModel (gen b) := fun y z => by
  have hn : ∀ x : Tangent, ‖x‖ ^ 2 = ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 := fun x => cayleyModel.norm_sq_eq x
  have h0 : ∀ x : Tangent, mom (gen b) x x none = ‖x.fst‖ ^ 2 - ‖x.snd‖ ^ 2 := fun x => by
    change ⟪mirror x, x⟫ = _
    rw [real_inner_comm, inner_self_mirror, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have h1 : ∀ (x : Tangent) (i : κ), mom (gen b) x x (some i) =
      2 * ⟪b i, mul (conj x.fst) x.snd⟫ := fun x i => by
    change ⟪cliff (b i) x, x⟫ = _
    rw [real_inner_comm, inner_self_cliff]
  have h2 : ∑ i, mom (gen b) y y (some i) * mom (gen b) z z (some i) =
      4 * ⟪mul (conj y.fst) y.snd, mul (conj z.fst) z.snd⟫ := by
    rw [← b.sum_inner_mul_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h1, h1, real_inner_comm (b i) (mul (conj y.fst) y.snd)]
    ring
  have h3 : cayleyModel.form (cayleyModel.φ y) (cayleyModel.φ z) =
      ‖y.fst‖ ^ 2 * ‖z.fst‖ ^ 2 + ‖y.snd‖ ^ 2 * ‖z.snd‖ ^ 2 +
        2 * ⟪mul (conj y.fst) y.snd, mul (conj z.fst) z.snd⟫ := rfl
  rw [h3, Fintype.sum_option, h2, h0, h0, hn y, hn z]
  ring

/-- **Property (T) of the isometry group of the Cayley hyperbolic plane.** There are a compact set
`K` and a constant `C` such that for every strongly continuous representation by isometries of a
real Hilbert space, a vector that is moved by at most `s` by the elements of `K` has a fixed vector
at distance at most `C s`. The theorem is due to B. Kostant. -/
theorem kazhdan_cayleyIsom :
    ∃ (K : Set CayleyIsom) (C : ℝ), IsCompact K ∧ 0 ≤ C ∧
      ∀ (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        (ρ : CayleyIsom →* (H ≃ₗᵢ[ℝ] H)) (_ : ∀ v, Continuous fun g => ρ g v) (v : H) (s : ℝ),
        0 ≤ s → (∀ g ∈ K, ‖ρ g v - v‖ ≤ s) → ∃ u : H, ‖u - v‖ ≤ C * s ∧ ∀ g, ρ g u = u := by
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure CayleyIsom, μ.IsHaarMeasure := ⟨Measure.haar, inferInstance⟩
  haveI := cayleyModel.isMulRightInvariant_isom μ
  exact exists_fixed_plane (isNine_gen (stdOrthonormalBasis ℝ Octonion))
    (fits_gen (stdOrthonormalBasis ℝ Octonion))
    (by
      have h := finrank_octonion
      rw [Fintype.card_option, Fintype.card_fin]
      omega) finrank_tangent μ

/-! ### The lattices -/

/-- A group of isometries that acts uniformly on the plane acts uniformly on the isometry group. -/
theorem isUniformAction_isom {E W V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ E] {M : Model E W V} {Γ : Type*} [Group Γ] (f : Γ →* M.Isom)
    (h : letI := MulAction.compHom M.Point f; IsUniformAction Γ M.Point) :
    IsUniformAction f.range M.Isom := by
  letI := MulAction.compHom M.Point f
  have hc : Continuous fun g : M.Isom => g (M.chart.symm 0) := IsomGroup.continuous_eval _
  refine ⟨fun γ => ?_, fun γ g hg => ?_, fun L L' hL hL' => ?_, ?_⟩
  · change Continuous fun g : M.Isom => (γ : M.Isom) * g
    exact continuous_const.mul continuous_id
  · have h1 : (γ : M.Isom) * g = g := hg
    exact Subtype.ext (mul_eq_right.1 h1)
  · refine ((h.finite_inter _ _ (hL.image hc) (hL'.image hc)).image f.rangeRestrict).subset ?_
    rintro ⟨_, γ, rfl⟩ ⟨g, hg, hγ⟩
    exact ⟨γ, ⟨g (M.chart.symm 0), ⟨g, hg, rfl⟩, f γ * g, hγ, rfl⟩, rfl⟩
  · obtain ⟨K, hK, hcov⟩ := h.cocompact
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (M.chart.symm 0)
    refine ⟨{g | dist (g (M.chart.symm 0)) (M.chart.symm 0) ≤ R},
      IsomGroup.isCompact_setOf_dist_le _ R, fun g => ?_⟩
    obtain ⟨γ, hγ⟩ := hcov (g (M.chart.symm 0))
    exact ⟨⟨f γ, γ, rfl⟩, hR hγ⟩

variable [MeasurableSpace Tangent] [BorelSpace Tangent]

/-- **A torsion-free cocompact lattice of the Cayley hyperbolic plane** that preserves the
orientation **has property (T).** -/
theorem hasKazhdanPropertyT_of_isPlaneLattice {Γ : Type v} [Group Γ] [MulAction Γ Tangent]
    (hΓ : IsPlaneLattice Γ) : HasKazhdanPropertyT.{v, 0} Γ := by
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure CayleyIsom, μ.IsHaarMeasure := ⟨Measure.haar, inferInstance⟩
  haveI := cayleyModel.isMulRightInvariant_isom μ
  haveI : Countable Γ := hΓ.isLattice_and_stronglyICC.1
  haveI : Countable hΓ.toIsom.range := hΓ.toIsom.rangeRestrict_surjective.countable
  have h1 : IsUniformAction hΓ.toIsom.range CayleyIsom :=
    isUniformAction_isom hΓ.toIsom
      (Model.isUniformAction_point (M := cayleyModel) hΓ.dist_eq hΓ.uniform)
  obtain ⟨K, C, hK, hC, h⟩ := kazhdan_cayleyIsom.{0}
  exact HasKazhdanPropertyT.of_mulEquiv (MonoidHom.ofInjective hΓ.toIsom_injective)
    (hasKazhdanPropertyT_of_isUniformAction μ hΓ.toIsom.range h1 hK hC h)

/-! ### The theorems on couplings, without property (T) as a premise -/

/-- **Theorem 2 for the Cayley hyperbolic plane.** Every ergodic coupling with itself of a
torsion-free cocompact lattice that preserves the orientation is given by isometries. -/
theorem planeTheoremTwo_of_isPlaneLattice {Γ : Type} [Group Γ] [MulAction Γ Tangent]
    (hΓ : IsPlaneLattice Γ) (Ω : Type v) [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MulAction (Γ × Γ) Ω] (m : Measure Ω) (hc : IsCoupling Γ Γ m) (he : IsErgodic Γ Γ m) :
    IsGivenByPlaneIsometries Γ m :=
  planeTheoremTwo.{0, v} Γ hΓ (hasKazhdanPropertyT_of_isPlaneLattice hΓ) Ω m hc he

variable {Γ : Type} [Group Γ] [MulAction Γ Tangent]

/-- **The isometry group of the Cayley hyperbolic plane is taut**, if the plane has a torsion-free
cocompact lattice `Γ` that preserves the orientation. -/
theorem planeIsTaut_of_isPlaneLattice (hΓ : IsPlaneLattice Γ) (μ : Measure CayleyIsom)
    [μ.IsHaarMeasure] : Couplings.IsTaut μ :=
  planeIsTaut hΓ (hasKazhdanPropertyT_of_isPlaneLattice hΓ) μ

/-- **All groups that are measure equivalent to a lattice.** Every countable group that is measure
equivalent to a lattice in the isometry group of the Cayley hyperbolic plane is a lattice in it, up
to a finite kernel, if the plane has a torsion-free cocompact lattice `Γ` that preserves the
orientation. The lattice `Γ` occurs only in the hypotheses. -/
theorem planeAllGroups_of_isPlaneLattice (hΓ : IsPlaneLattice Γ) (μ : Measure CayleyIsom)
    [μ.IsHaarMeasure] (Λ : Type) [Group Λ] [Countable Λ] (Γ' : Subgroup CayleyIsom)
    (hΓ' : Couplings.IsLattice μ Γ') (h : MeasureEquivalent Λ Γ') :
    ∃ ρ : Λ →* CayleyIsom, Finite ρ.ker ∧ Couplings.IsLattice μ ρ.range :=
  planeAllGroups hΓ (hasKazhdanPropertyT_of_isPlaneLattice hΓ) μ Λ Γ' hΓ' h

end GroupApproximation.Taut.Kazhdan
