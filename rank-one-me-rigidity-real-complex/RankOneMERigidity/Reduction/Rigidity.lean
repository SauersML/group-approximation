/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Reduction.Degree
public import RankOneMERigidity.Reduction.Orientation
public import RankOneMERigidity.Taut.Couplings.Isom

/-!
# Rigidity in even real dimension at least 6, from the degree

The boundary maps, the natural maps, their degrees and the volume argument are those of the proof
for integrable couplings. The reduction from all measure equivalent groups to the couplings of one
lattice is that of Bader, Furman and Sauer. The step that is not proved, `OpenDegreeStep`,
is a hypothesis.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace RankOneMERigidity.Lib.Taut

open Deform
open scoped ChartAction

universe u v

variable {K : Type u} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  {n : ℕ}

/-- Every ergodic coupling with itself of an orientation preserving cocompact lattice is given by
isometries, if the degrees of the natural maps are not zero. -/
theorem isGivenByIsometries_of_degree [MeasurableSpace K] [BorelSpace K]
    (hdeg : NaturalDegreeNeZero.{u, v} K n) (hn : 2 ≤ n) (hN : 4 ≤ n * Module.finrank ℝ K)
    {Γ : Subgroup (hypGroup K n)} (hΓ : IsUniformLattice Γ)
    (hO : OrientedInChart Γ (Hyp.val : Hyp K n → V K n)) {Ω : Type v} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MulAction (Γ × Γ) Ω] {m : Measure Ω} (hc : IsCoupling Γ Γ m)
    (he : IsErgodic Γ Γ m) : IsGivenByIsometries Γ Γ (Hyp K n) m := by
  obtain ⟨𝓗, h𝓗⟩ := hypSpaceExists K n hn
  obtain ⟨𝓑, h𝓑⟩ := Bary.hypBarycentreExists K n hn hN 𝓗 h𝓗
  obtain ⟨D, hD⟩ := exists_isChartDomain hΓ
  haveI : Countable Γ := Quotient.countable_of_isUniformLattice hΓ
  haveI : SigmaFinite m := hc.sigmaFinite
  choose Φ hΦm hΦe hΦa using Boundary.boundaryStatement K n hn Γ hΓ Ω m hc he
  choose X hX using fun i => hc.exists_isSideDomain i
  have hν : 𝓗.ν 0 = visual0 K n := by rw [h𝓗.ν_eq, chart_zero, visual_zero]
  have hN' : 4 ≤ Module.finrank ℝ (V K n) := by rwa [finrank_V]
  obtain ⟨Θ, hΘm, hΘ, hΘe⟩ := exists_isometries_of_degree_ne_zero 𝓑 hN'
    (hypActionStatement K n 𝓗 𝓑 h𝓗 h𝓑 Γ hO)
    hc.ne_zero hc.measurePreserving (X := X) (fun i => (hX i).measurableSet)
    (fun i => (hX i).measure_ne_top) (fun i => (hX i).existsUnique.mono fun ω hω => hω.exists)
    hD.measurableSet (vol_ne_top 𝓗 hD.isCompact_closure)
    (ae_of_all _ fun y => (hD.existsUnique y).exists) hΦm
    (fun i γ => by have h := hΦe i γ; rw [← hν] at h; exact h)
    (fun i => by have h := hΦa i; rw [← hν] at h; exact h)
    (fun i j Q hQ hQc hQe hQi => degreeStatement K n hn 𝓗 h𝓗 Γ hΓ hO Ω m hc he X D hX hD i j Q
      hQ (ae_of_all _ fun ω => (hQc ω).locallyLipschitz) hQe hQi)
    (fun Ψ hm ha hq i d hd => hdeg 𝓗 h𝓗 𝓑 h𝓑 Γ hΓ hO Ω m hc he X D hX hD Ψ hm ha hq i d hd)
  refine ⟨fun ω => toIsometryEquiv h𝓗 (Θ ω) (hΘ ω).1 (hΘ ω).2, fun y => ?_, fun a b => ?_⟩
  · change Measurable fun ω => (chart (Θ ω (chart.symm y)) : Hyp K n)
    exact chart.continuous.measurable.comp (hΘm (chart.symm y))
  · filter_upwards [hΘe (a, b)] with ω hω y
    have h1 : chart.symm (a • y) = a • (chart.symm y : V K n) :=
      (congrArg (fun z : Hyp K n => chart.symm ((a : hypGroup K n) • z))
        (chart.apply_symm_apply y)).symm
    have h2 : Θ ((a, b) • ω) (a • chart.symm y) = b • Θ ω (chart.symm y) := hω (chart.symm y)
    change chart (Θ ((a, b) • ω) (chart.symm (a • y))) = b • (chart (Θ ω (chart.symm y)) : Hyp K n)
    rw [h1, h2]
    exact chart_smul (b : hypGroup K n) _

end RankOneMERigidity.Lib.Taut

namespace RankOneMERigidity.Lib.Taut

variable (K : Type) [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  (n : ℕ) (hstep : OpenDegreeStep)

include hstep in
/-- A lattice all of whose ergodic self-couplings are given by isometries. -/
theorem exists_rigid_lattice (hn : 2 ≤ n) (hN : 6 ≤ n * Module.finrank ℝ K)
    (hev : Even (n * Module.finrank ℝ K)) (hex : ExistsUniformLattice K n) :
    ∃ Γ : Subgroup (hypGroup K n), IsUniformLattice Γ ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MulAction (Γ × Γ) Ω]
        (m : Measure Ω), IsCoupling Γ Γ m → IsErgodic Γ Γ m →
          IsGivenByIsometries Γ Γ (Hyp K n) m := by
  obtain ⟨Γ, hΓ, hO⟩ := exists_oriented_uniformLattice K n hex
  refine ⟨Γ, hΓ, fun Ω _ _ _ m hc he => ?_⟩
  letI : MeasurableSpace K := borel K
  haveI : BorelSpace K := ⟨rfl⟩
  exact isGivenByIsometries_of_degree (hstep K n hn hN hev) hn (by omega) hΓ hO hc he

include hstep in
/-- The isometry group is taut. -/
theorem isTaut_evenDim (hn : 2 ≤ n) (hN : 6 ≤ n * Module.finrank ℝ K)
    (hev : Even (n * Module.finrank ℝ K)) (hex : ExistsUniformLattice K n)
    (μ : Measure (Hyp K n ≃ᵢ Hyp K n)) [μ.IsHaarMeasure] : Couplings.IsTaut μ := by
  obtain ⟨Γ, hΓ, h⟩ := exists_rigid_lattice K n hstep hn hN hev hex
  exact Couplings.isTaut_isom hn hΓ h μ

include hstep in
/-- All countable groups that are measure equivalent to a lattice are lattices, up to a finite
kernel. -/
theorem measureEquivalent_evenDim (hn : 2 ≤ n) (hN : 6 ≤ n * Module.finrank ℝ K)
    (hev : Even (n * Module.finrank ℝ K)) (hex : ExistsUniformLattice K n)
    (μ : Measure (Hyp K n ≃ᵢ Hyp K n)) [μ.IsHaarMeasure] (Λ : Type) [Group Λ] [Countable Λ]
    (Γ' : Subgroup (Hyp K n ≃ᵢ Hyp K n)) (hΓ' : Couplings.IsLattice μ Γ')
    (hme : MeasureEquivalent Λ Γ') :
    ∃ ρ : Λ →* (Hyp K n ≃ᵢ Hyp K n), Finite ρ.ker ∧ Couplings.IsLattice μ ρ.range := by
  obtain ⟨Γ, hΓ, h⟩ := exists_rigid_lattice K n hstep hn hN hev hex
  haveI : IsIsometricSMul Γ (Hyp K n) := isIsometricSMul_subgroup Γ
  have ha : IsUniformAction Γ (Hyp K n) := uniformActionOfLattice K n Γ hΓ
  haveI : Countable Γ := countable_of_isUniformAction ha
  haveI : μ.IsMulRightInvariant := isMulRightInvariant_hyp K n μ
  refine Couplings.rigidityStatement Γ (Hyp K n ≃ᵢ Hyp K n) Λ μ (IsomGroup.isomHom Γ (Hyp K n))
    (IsomGroup.isomHom_injective ha) (IsomGroup.isLattice_range ha μ) (stronglyICC_isomHom hn ha)
    ?_ Γ' hΓ' hme
  intro Ω _ _ _ m hm he
  exact IsomGroup.exists_isTautening (h Ω m hm he)

end RankOneMERigidity.Lib.Taut
