/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Whitney.Cutoff
public import RankOneMERigidity.Taut.Frame.Assembly
public import RankOneMERigidity.Taut.Quotient.Motion
public import RankOneMERigidity.Taut.Lattice.Hyp

/-!
# The cover, the frame and the fundamental domain of a cocompact lattice
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace RankOneMERigidity.Lib.Taut

open Deform Whitney Quotient
open scoped ChartAction

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  [MeasurableSpace K] [BorelSpace K] {n : ℕ}

/-- A motion is smooth in the chart. -/
theorem contDiff_smul_top (g : hypGroup K n) : ContDiff ℝ ∞ fun y : V K n => g • y := by
  have h1 : ContDiff ℝ ∞ fun z : V K n => ((g • chart z : Hyp K n) : V K n) :=
    ((contDiffOn_frac_ball g).of_le (by simp)).comp_contDiff contDiff_val_chart
      fun z => mem_ball_zero_iff.2 (chart z : Hyp K n).norm_lt
  have h : (fun y : V K n => g • y) = fun y =>
      (OpenPartialHomeomorph.univUnitBall (E := V K n)).symm ((g • chart y : Hyp K n) : V K n) :=
    funext fun y => chart_symm_eq (g • chart y)
  rw [h]
  exact OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.comp_contDiff h1
    fun y => mem_ball_zero_iff.2 (g • chart y : Hyp K n).norm_lt

/-- A cocompact lattice has a compactly supported bump whose translates cover the chart. -/
theorem exists_cover {Γ : Subgroup (hypGroup K n)} (hΓ : IsUniformLattice Γ) :
    ∃ c : Cover Γ (V K n), True := by
  have act := uniformActionOfLattice K n Γ hΓ
  obtain ⟨C, hC, hcov⟩ := act.cocompact
  set C' : Set (V K n) := (chart : V K n → Hyp K n) ⁻¹' C with hC'
  have hC'c : IsCompact C' := (Homeomorph.isCompact_preimage chart).2 hC
  obtain ⟨R, hR⟩ := hC'c.isBounded.subset_closedBall (0 : V K n)
  set χ : ContDiffBump (0 : V K n) :=
    ⟨max R 0 + 1, max R 0 + 2, add_pos_of_nonneg_of_pos (le_max_right _ _) one_pos,
      by linarith⟩ with hχ
  have hsmul : ∀ (g : Γ) (y : V K n), chart (g • y) = g • (chart y : Hyp K n) := fun g y =>
    chart_smul (g : hypGroup K n) y
  refine ⟨{ smooth := fun g => contDiff_smul_top (g : hypGroup K n)
            proper := fun A B hA hB => ?_
            χ := χ
            χ_smooth := χ.contDiff
            χ_nonneg := fun y => χ.nonneg
            χ_compact := χ.hasCompactSupport
            covers := fun y => ?_ }, trivial⟩
  · have h := act.finite_inter _ _ (hA.image chart.continuous) (hB.image chart.continuous)
    refine (h.preimage (inv_injective.injOn)).subset ?_
    rintro g ⟨y, hy, hgy⟩
    exact ⟨chart y, mem_image_of_mem _ hy, g⁻¹ • y, hgy, hsmul _ _⟩
  · obtain ⟨g, hg⟩ := hcov (chart y)
    refine ⟨g⁻¹, ?_⟩
    have h1 : g • y ∈ Metric.closedBall (0 : V K n) χ.rIn := by
      have h2 : g • y ∈ C' := by
        change chart (g • y) ∈ C
        rw [hsmul]
        exact hg
      refine Metric.closedBall_subset_closedBall ?_ (hR h2)
      exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
    rw [inv_inv, χ.one_of_mem_closedBall h1]
    exact one_ne_zero

/-- The frame of the chart, for which the lattice acts isometrically. -/
noncomputable def latticeFrame {𝓗 : Space (V K n) (Bdry K n)} (h𝓗 : IsHypSpace 𝓗)
    {Γ : Subgroup (hypGroup K n)} (c : Cover Γ (V K n)) : Frame c where
  L := 𝓗.L
  cont := 𝓗.L_cont
  cont_symm := continuous_symm 𝓗.L_cont
  isometry g y := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]
    exact (norm_frameDeriv_smul h𝓗.frame_eq (g : hypGroup K n) y v).le

/-- The fundamental domain of the chart, for the volume. -/
theorem exists_domain {𝓗 : Space (V K n) (Bdry K n)} (h𝓗 : IsHypSpace 𝓗) (𝓑 : Barycentre 𝓗)
    (h𝓑 : BarEquivariant 𝓑) {Γ : Subgroup (hypGroup K n)} (hΓ : IsUniformLattice Γ)
    (hO : OrientedInChart Γ (Hyp.val : Hyp K n → V K n)) (c : Cover Γ (V K n)) :
    ∃ _ : Domain c 𝓗.vol, True := by
  obtain ⟨D, hD⟩ := exists_isChartDomain hΓ
  have act := hypActionStatement K n 𝓗 𝓑 h𝓗 h𝓑 Γ hO
  exact ⟨⟨D, hD.measurableSet, hD.isCompact_closure, vol_ne_top 𝓗 hD.isCompact_closure,
    hD.existsUnique, act.measurePreserving⟩, trivial⟩

end RankOneMERigidity.Lib.Taut
