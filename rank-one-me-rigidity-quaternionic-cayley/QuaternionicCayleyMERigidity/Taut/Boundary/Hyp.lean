/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Bary.Model
public import QuaternionicCayleyMERigidity.Taut.Boundary.Axis
public import QuaternionicCayleyMERigidity.Taut.Boundary.Maps
public import QuaternionicCayleyMERigidity.Taut.Frame.Interface
public import QuaternionicCayleyMERigidity.Taut.Lattice.Action
public import QuaternionicCayleyMERigidity.Taut.Lattice.Proper
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.Topology.Compactness.Lindelof

/-!
# The boundary maps of a coupling of a cocompact lattice with itself

`boundaryStatement` proves the statement `BoundaryStatement` of `Frame/Interface.lean`: an ergodic
coupling of a torsion-free cocompact lattice of `O(n,1)`, `U(n,1)` or `Sp(n,1)` with itself has
measurable equivariant boundary maps in both directions, and the images of the visual measure have
no atoms.

It is `exists_boundaryMap_left` and `exists_boundaryMap_right` for the ball model.  The centre of a
measure is its barycentre (`Bary.hypBar`), a point of the ball gives back its visual measure, the
gauge on the sphere is `|1 - ⟨ξ, η⟩|`, and the translations, the unipotent elements and the rays are
those of `Axis.lean`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace QuaternionicCayleyMERigidity.Lib.Taut.Boundary

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  [MeasurableSpace K] [BorelSpace K] {n : ℕ}

omit [MeasurableSpace K] [BorelSpace K] in
theorem measurable_visual_density : Measurable (Function.uncurry fun (y : Hyp K n) (ξ : Bdry K n) =>
    ENNReal.ofReal (Real.exp (-(entropy K n * buse ξ y)))) := by
  have h1 : Continuous fun p : Hyp K n × Bdry K n => buse p.2 p.1 :=
    (continuous_buse (K := K) (n := n)).comp' (f := fun p : Hyp K n × Bdry K n => (p.2, p.1))
      (continuous_snd.prodMk continuous_fst)
  have h2 : Continuous fun p : Hyp K n × Bdry K n => Real.exp (-(entropy K n * buse p.2 p.1)) :=
    Real.continuous_exp.comp (continuous_const.mul h1).neg
  rw [Function.uncurry_def]
  exact h2.measurable.ennreal_ofReal

variable (K n) in
/-- The visual measures of the points of the ball, as a kernel. -/
noncomputable def visualKernel : Kernel (Hyp K n) (Bdry K n) :=
  (Kernel.const (Hyp K n) (visual0 K n)).withDensity fun y ξ =>
    ENNReal.ofReal (Real.exp (-(entropy K n * buse ξ y)))

theorem visualKernel_apply (y : Hyp K n) : visualKernel K n y = visual y := by
  rw [visualKernel, Kernel.withDensity_apply _ measurable_visual_density, Kernel.const_apply]
  rfl

/-- The barycentre and the visual measures. -/
theorem hasCentre_bdry (hN : 2 ≤ n * Module.finrank ℝ K) :
    HasCentre (hypGroup K n) (Bdry K n) (Hyp K n) := by
  refine ⟨Bary.hypBar, visualKernel K n, ⟨fun y => ?_⟩,
    (Bary.measurable_hypBar K n).comp measurable_subtype_coe, fun g μ hμ => ?_, fun g y => ?_⟩
  · rw [visualKernel_apply]
    exact isProbabilityMeasure_visual hN y
  · haveI := hμ.1
    exact Bary.hypBar_smul g μ hμ.2
  · rw [visualKernel_apply, visualKernel_apply]
    exact (map_smul_visual hN g y).symm

theorem quasiMeasurePreserving_visual0 (hN : 2 ≤ n * Module.finrank ℝ K) (g : hypGroup K n) :
    MeasureTheory.QuasiMeasurePreserving (fun ξ : Bdry K n => g • ξ) (visual0 K n) (visual0 K n) := by
  refine ⟨(continuous_const_smul g).measurable.aemeasurable, ?_⟩
  have h := visual_absolutelyContinuous (g • (0 : Hyp K n)) 0
  rwa [← map_smul_visual0 hN, visual_zero] at h

theorem infinite_bdry (hN : 2 ≤ n * Module.finrank ℝ K) : Infinite (Bdry K n) := by
  haveI := isProbabilityMeasure_visual0 (K := K) hN
  haveI := noAtoms_visual (K := K) hN (0 : Hyp K n)
  refine not_finite_iff_infinite.1 fun hf => ?_
  have h1 : visual (0 : Hyp K n) Set.univ = 0 := (Set.toFinite _).measure_zero _
  rw [visual_zero, measure_univ] at h1
  exact one_ne_zero h1

variable (K n) in
/-- **Lemma 1 for hyperbolic space.** -/
theorem boundaryStatement : BoundaryStatement K n := by
  intro hn Γ hΓ Ω _ _ _ m hc he i
  have hN : 2 ≤ n * Module.finrank ℝ K :=
    hn.trans (Nat.le_mul_of_pos_right n Module.finrank_pos)
  letI : MeasurableSpace (hypGroup K n) := borel _
  haveI : BorelSpace (hypGroup K n) := ⟨rfl⟩
  haveI : PolishSpace (Bdry K n) := Bdry.isClosedEmbedding_val.polishSpace
  haveI := isProbabilityMeasure_visual0 (K := K) hN
  haveI : NullSingletonClass (visual0 K n) := by
    have h := noAtoms_visual (K := K) hN (0 : Hyp K n)
    rwa [visual_zero] at h
  haveI := infinite_bdry (K := K) hN
  haveI := isPretransitive_bdry (K := K) (n := n)
  haveI := hΓ.discrete
  haveI : Countable Γ := countable_of_Lindelof_of_discrete
  have hu := uniformActionOfLattice K n Γ hΓ
  haveI : ProperlyDiscontinuousSMul Γ (Hyp K n) := by
    constructor
    intro A B hA hB
    refine (hu.finite_inter A B hA hB).subset ?_
    rintro g ⟨_, ⟨y, hy, rfl⟩, hy'⟩
    exact ⟨y, hy, hy'⟩
  have hF := fundamentalDomainOfUniform Γ (Hyp K n) hu
  have hproper : ∀ L : Set (Hyp K n), IsCompact L →
      ∃ C : Set (hypGroup K n), IsCompact C ∧ ∀ g : hypGroup K n, g • (0 : Hyp K n) ∈ L → g ∈ C :=
    fun L hL => by
      obtain ⟨C, hC, h⟩ := exists_isCompact_of_smul_mem (isCompact_singleton (x := 0)) hL
      exact ⟨C, hC, fun g hg => h g ⟨0, rfl, hg⟩⟩
  obtain ⟨ξ⟩ : Nonempty (Bdry K n) := nonempty_of_isProbabilityMeasure (visual0 K n)
  cases i with
  | true =>
    obtain ⟨Φ, hΦ, hΦeq, hΦ0⟩ := exists_boundaryMap_left hc he
      (quasiMeasurePreserving_visual0 hN) (northSouth ξ) (rays Γ) 0 hproper hF hF
      (hasCentre_bdry hN) (hasGauge_bdry K n)
    exact ⟨Φ, hΦ, fun γ => hΦeq γ.1 γ.2, hΦ0⟩
  | false =>
    obtain ⟨Φ, hΦ, hΦeq, hΦ0⟩ := exists_boundaryMap_right hc he
      (quasiMeasurePreserving_visual0 hN) (northSouth ξ) (rays Γ) 0 hproper hF hF
      (hasCentre_bdry hN) (hasGauge_bdry K n)
    exact ⟨Φ, hΦ, fun γ => hΦeq γ.1 γ.2, hΦ0⟩

end QuaternionicCayleyMERigidity.Lib.Taut.Boundary
