/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Area.Statement
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Hausdorff

set_option autoImplicit false

/-!
# Critical values of a locally Lipschitz map form a null set

A locally Lipschitz map of a finite-dimensional space to itself sends null sets to null sets, and
by the theorem of Rademacher it is differentiable almost everywhere. So the points at which it is
not differentiable have an image of measure `0`. For the points with Jacobian `0` this is the
lemma of Sard in equal dimensions, which is in Mathlib.
-/

@[expose] public section

open MeasureTheory Set Topology Module
open scoped NNReal ENNReal

namespace QuaternionicCayleyMERigidity.Lib.Taut.Area

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem image_null_of_lipschitzOnWith {K : ℝ≥0} {Q : E → E} {s : Set E}
    (hQ : LipschitzOnWith K Q s) (hs : μ s = 0) : μ (Q '' s) = 0 := by
  have h₁ : (Measure.hausdorffMeasure (finrank ℝ E) : Measure E) ≪ μ :=
    Measure.absolutelyContinuous_isAddHaarMeasure _ _
  have h₂ : μ ≪ (Measure.hausdorffMeasure (finrank ℝ E) : Measure E) :=
    Measure.absolutelyContinuous_isAddHaarMeasure _ _
  have h := hQ.hausdorffMeasure_image_le (d := finrank ℝ E) (Nat.cast_nonneg _)
  rw [h₁ hs, mul_zero] at h
  exact h₂ (nonpos_iff_eq_zero.1 h)

/-- A locally Lipschitz map sends null sets to null sets. -/
theorem image_null {U : Set E} {Q : E → E} (hQ : LocallyLipschitzOn U Q) {s : Set E}
    (hsU : s ⊆ U) (hs : μ s = 0) : μ (Q '' s) = 0 := by
  have hQ' : ∀ x ∈ U, ∃ K, ∃ t ∈ 𝓝[U] x, LipschitzOnWith K Q t := fun x hx => hQ hx
  choose! K t ht hL using hQ'
  obtain ⟨c, hcU, hc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin ht
  have hsub : Q '' s ⊆ ⋃ x ∈ c, Q '' (s ∩ t x) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hcov (hsU hy))
    exact mem_iUnion₂.2 ⟨x, hx, y, ⟨hy, hyx⟩, rfl⟩
  refine measure_mono_null hsub ((measure_biUnion_null_iff hc).2 fun x hx => ?_)
  exact image_null_of_lipschitzOnWith μ ((hL x (hcU hx)).mono inter_subset_right)
    (measure_mono_null inter_subset_left hs)

/-- The theorem of Rademacher for locally Lipschitz maps. -/
theorem ae_differentiableAt {U : Set E} {Q : E → E} (hU : IsOpen U)
    (hQ : LocallyLipschitzOn U Q) : ∀ᵐ y ∂μ, y ∈ U → DifferentiableAt ℝ Q y := by
  have hQ' : ∀ x ∈ U, ∃ K, ∃ t ∈ 𝓝[U] x, LipschitzOnWith K Q t := fun x hx => hQ hx
  choose! K t ht hL using hQ'
  have ht' : ∀ x ∈ U, interior (t x) ∈ 𝓝[U] x := fun x hx =>
    mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 (hU.nhdsWithin_eq hx ▸ ht x hx))
  obtain ⟨c, hcU, hc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin ht'
  have h : ∀ x ∈ c, ∀ᵐ y ∂μ, y ∈ interior (t x) → DifferentiableAt ℝ Q y := by
    intro x hx
    have hx' := ((hL x (hcU hx)).mono interior_subset).ae_differentiableWithinAt_of_mem (μ := μ)
    filter_upwards [hx'] with y hy hyt
    exact (hy hyt).differentiableAt (isOpen_interior.mem_nhds hyt)
  filter_upwards [(ae_ball_iff hc).2 h] with y hy hyU
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hcov hyU)
  exact hy x hx hyx

theorem criticalValuesNull : CriticalValuesNull μ := by
  intro U Q hU hQ
  have h₁ : μ (Q '' {y | y ∈ U ∧ ¬DifferentiableAt ℝ Q y}) = 0 := by
    refine image_null μ hQ (fun y hy => hy.1) ?_
    have h := ae_differentiableAt μ hU hQ
    rw [ae_iff] at h
    simpa only [Classical.not_imp] using h
  have h₂ : μ (Q '' {y | DifferentiableAt ℝ Q y ∧ (fderiv ℝ Q y).det = 0}) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ (f' := fderiv ℝ Q)
      (fun y hy => hy.1.hasFDerivAt.hasFDerivWithinAt) fun y hy => hy.2
  filter_upwards [compl_mem_ae_iff.2 h₁, compl_mem_ae_iff.2 h₂] with z hz₁ hz₂ y hy hyz
  have hd : DifferentiableAt ℝ Q y := by
    by_contra hd
    exact hz₁ ⟨y, ⟨hy, hd⟩, hyz⟩
  exact ⟨hd, fun h0 => hz₂ ⟨y, ⟨hd, h0⟩, hyz⟩⟩

end QuaternionicCayleyMERigidity.Lib.Taut.Area
