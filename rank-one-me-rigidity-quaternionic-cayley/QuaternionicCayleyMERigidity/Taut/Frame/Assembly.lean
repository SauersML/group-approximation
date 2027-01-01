/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Deform.Theorem
public import QuaternionicCayleyMERigidity.Taut.Frame.Coupling
public import QuaternionicCayleyMERigidity.Taut.Frame.Interface
public import QuaternionicCayleyMERigidity.Taut.Lattice.Action
public import QuaternionicCayleyMERigidity.Taut.Lattice.Proper
public import QuaternionicCayleyMERigidity.Taut.Quotient.Hyp
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Theorem 1 from the statements on hyperbolic space

`isGivenByIsometries_of_pieces`: the theorem of `Deform/Theorem.lean` is about a space in a chart, a
barycentre, boundary maps, maps with integrable minors and their degree. Here these data are supplied
for `Hyp K n` by the statements of `Frame/Interface.lean`, and the isometries of the chart are read as
isometries of `Hyp K n`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace QuaternionicCayleyMERigidity.Lib.Taut

open Deform
open scoped ChartAction

universe u v

variable {K : Type u} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  [MeasurableSpace K] [BorelSpace K] {n : ℕ}

/-- A cocompact lattice has a fundamental domain in the chart, inside a compact set. -/
theorem exists_isChartDomain {Γ : Subgroup (hypGroup K n)} (hΓ : IsUniformLattice Γ) :
    ∃ D : Set (V K n), IsChartDomain Γ D := by
  obtain ⟨F, hF, hFc, hFu⟩ :=
    fundamentalDomainOfUniform Γ (Hyp K n) (uniformActionOfLattice K n Γ hΓ)
  refine ⟨(chart : V K n → Hyp K n) ⁻¹' F, chart.continuous.measurable hF, ?_, fun y => ?_⟩
  · rw [← Homeomorph.preimage_closure]
    exact (Homeomorph.isCompact_preimage chart).2 hFc
  · obtain ⟨g, hg, hu⟩ := hFu (chart y)
    have h1 : ∀ g' : Γ, chart (g' • y) = g' • (chart y : Hyp K n) := fun g' =>
      chart_smul (g' : hypGroup K n) y
    refine ⟨g, ?_, fun g' hg' => hu g' ?_⟩
    · change chart (g • y) ∈ F
      rw [h1]
      exact hg
    · change g' • (chart y : Hyp K n) ∈ F
      rw [← h1]
      exact hg'

/-- The volume of a set inside a compact set is finite. -/
theorem vol_ne_top (𝓗 : Space (V K n) (Bdry K n)) {D : Set (V K n)} (hD : IsCompact (closure D)) :
    𝓗.vol D ≠ ∞ := by
  have h1 : Continuous fun y => (𝓗.L y : V K n →L[ℝ] V K n).det :=
    ContinuousLinearMap.continuous_det.comp 𝓗.L_cont
  haveI : IsLocallyFiniteMeasure 𝓗.vol := IsLocallyFiniteMeasure.withDensity_ofReal h1
  exact ((measure_mono subset_closure).trans_lt hD.measure_lt_top).ne

/-- A bijection of `K ^ n` onto itself that preserves the distance, read as an isometry of hyperbolic
space. -/
noncomputable def toIsometryEquiv {𝓗 : Space (V K n) (Bdry K n)} (h : IsHypSpace 𝓗)
    (T : V K n → V K n) (hb : Function.Bijective T) (hd : ∀ y z, 𝓗.dist (T y) (T z) = 𝓗.dist y z) :
    Hyp K n ≃ᵢ Hyp K n where
  toEquiv := chart.symm.toEquiv.trans ((Equiv.ofBijective T hb).trans chart.toEquiv)
  isometry_toFun := isometry_iff_dist_eq.2 fun x y => by
    change dist (chart (T (chart.symm x)) : Hyp K n) (chart (T (chart.symm y))) = dist x y
    rw [← h.dist_eq, hd, h.dist_eq, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

/-- **Theorem 1 from the statements on hyperbolic space.** -/
theorem isGivenByIsometries_of_pieces (hspace : HypSpaceExists K n)
    (hbar : HypBarycentreExists K n) (haction : HypActionStatement K n)
    (hboundary : BoundaryStatement.{u, v} K n) (hdegree : DegreeStatement.{u, v} K n)
    (hintegrable : IntegrableStatement.{u, v} K n) (hn : 2 ≤ n) (hN : 4 ≤ n * Module.finrank ℝ K)
    {Γ : Subgroup (hypGroup K n)} (hΓ : IsUniformLattice Γ)
    (hO : OrientedInChart Γ (Hyp.val : Hyp K n → V K n)) {Ω : Type v} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MulAction (Γ × Γ) Ω] {m : Measure Ω} (hc : IsCoupling Γ Γ m)
    (he : IsErgodic Γ Γ m) (hi : IsIntegrable Γ Γ m) :
    IsGivenByIsometries Γ Γ (Hyp K n) m := by
  obtain ⟨𝓗, h𝓗⟩ := hspace hn
  obtain ⟨𝓑, h𝓑⟩ := hbar hn hN 𝓗 h𝓗
  obtain ⟨D, hD⟩ := exists_isChartDomain hΓ
  haveI : Countable Γ := Quotient.countable_of_isUniformLattice hΓ
  haveI : SigmaFinite m := hc.sigmaFinite
  choose Φ hΦm hΦe hΦa using hboundary hn Γ hΓ Ω m hc he
  choose X hX S hSm hSc hSe hSi using fun i => hintegrable hn 𝓗 h𝓗 Γ hΓ Ω m hc hi i D hD
  have hν : 𝓗.ν 0 = visual0 K n := by rw [h𝓗.ν_eq, chart_zero, visual_zero]
  have hN' : 4 ≤ Module.finrank ℝ (V K n) := by rwa [finrank_V]
  obtain ⟨Θ, hΘm, hΘ, hΘe⟩ := exists_equivariant_isometries 𝓑 hN' (haction 𝓗 𝓑 h𝓗 h𝓑 Γ hO)
    hc.ne_zero hc.measurePreserving (X := X) (fun i => (hX i).measurableSet)
    (fun i => (hX i).measure_ne_top) (fun i => (hX i).existsUnique.mono fun ω hω => hω.exists)
    hD.measurableSet (vol_ne_top 𝓗 hD.isCompact_closure)
    (ae_of_all _ fun y => (hD.existsUnique y).exists) hΦm
    (fun i γ => by have h := hΦe i γ; rw [← hν] at h; exact h)
    (fun i => by have h := hΦa i; rw [← hν] at h; exact h) hSm hSc hSe hSi
    (fun i j Q hQ hQc hQe hQi => hdegree hn 𝓗 h𝓗 Γ hΓ hO Ω m hc he X D hX hD i j Q hQ
      (ae_of_all _ fun ω => (hQc ω).locallyLipschitz) hQe hQi)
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

/-- The statement on the degree, in the form used above. -/
theorem degreeStatement (K : Type u) [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K]
    [IsHypScalar K] [MeasurableSpace K] [BorelSpace K] (n : ℕ) : DegreeStatement.{u, v} K n := by
  intro hn 𝓗 h𝓗 Γ hΓ hO Ω _ _ _ m hc he X D hX hD i j Q hQ hQL hQe hQi
  exact Quotient.exists_hasDegree hn 𝓗 h𝓗.frame_eq hΓ hO hc he (hX i) (hX j) hD.measurableSet
    hD.isCompact_closure hD.existsUnique hQ hQL hQe hQi

end QuaternionicCayleyMERigidity.Lib.Taut
