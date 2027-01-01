/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false

/-!
# From nonnegative functions to all integrable functions

Let `T : X → Y` carry the measure with density `j` on `X` to the measure with density `N` on `Y`.
If this is known through the integrals of nonnegative measurable functions, it also holds for
functions that are measurable almost everywhere, and for integrable functions with values in a
normed space. The density `N` may be infinite where the function is `0`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace QuaternionicCayleyMERigidity.Lib.Taut.Area

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {ρ : Measure X} {σ : Measure Y}
  {T : X → Y} {j : X → ℝ≥0∞} {N : Y → ℝ≥0∞}

theorem map_withDensity (hT : AEMeasurable T ρ) (hj : AEMeasurable j ρ) (hN : AEMeasurable N σ)
    (h : ∀ f : Y → ℝ≥0∞, Measurable f → ∫⁻ x, j x * f (T x) ∂ρ = ∫⁻ y, N y * f y ∂σ) :
    (ρ.withDensity j).map T = σ.withDensity N := by
  have hT' : AEMeasurable T (ρ.withDensity j) := hT.mono_ac (withDensity_absolutelyContinuous ρ j)
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  calc ∫⁻ y, f y ∂(ρ.withDensity j).map T
      = ∫⁻ x, f (T x) ∂ρ.withDensity j := lintegral_map' hf.aemeasurable hT'
    _ = ∫⁻ x, j x * f (T x) ∂ρ :=
        lintegral_withDensity_eq_lintegral_mul₀ hj (hf.comp_aemeasurable hT)
    _ = ∫⁻ y, N y * f y ∂σ := h f hf
    _ = ∫⁻ y, f y ∂σ.withDensity N :=
        (lintegral_withDensity_eq_lintegral_mul₀ hN hf.aemeasurable).symm

theorem lintegral_transfer (hT : AEMeasurable T ρ) (hj : AEMeasurable j ρ) (hN : AEMeasurable N σ)
    (h : ∀ f : Y → ℝ≥0∞, Measurable f → ∫⁻ x, j x * f (T x) ∂ρ = ∫⁻ y, N y * f y ∂σ)
    {f : Y → ℝ≥0∞} (hf : AEMeasurable f σ) :
    ∫⁻ x, j x * f (T x) ∂ρ = ∫⁻ y, N y * f y ∂σ := by
  have hT' : AEMeasurable T (ρ.withDensity j) := hT.mono_ac (withDensity_absolutelyContinuous ρ j)
  have hmap := map_withDensity hT hj hN h
  have hf' : AEMeasurable f ((ρ.withDensity j).map T) := by
    rw [hmap]
    exact hf.mono_ac (withDensity_absolutelyContinuous σ N)
  calc ∫⁻ x, j x * f (T x) ∂ρ
      = ∫⁻ x, f (T x) ∂ρ.withDensity j :=
        (lintegral_withDensity_eq_lintegral_mul₀' hj (hf'.comp_aemeasurable hT')).symm
    _ = ∫⁻ y, f y ∂(ρ.withDensity j).map T := (lintegral_map' hf' hT').symm
    _ = ∫⁻ y, f y ∂σ.withDensity N := by rw [hmap]
    _ = ∫⁻ y, N y * f y ∂σ := lintegral_withDensity_eq_lintegral_mul₀ hN hf

theorem integral_transfer {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hT : AEMeasurable T ρ) (hj : AEMeasurable j ρ) (hj' : ∀ᵐ x ∂ρ, j x < ∞) (hN : Measurable N)
    (h : ∀ f : Y → ℝ≥0∞, Measurable f → ∫⁻ x, j x * f (T x) ∂ρ = ∫⁻ y, N y * f y ∂σ)
    {f : Y → F} (hf : AEStronglyMeasurable f σ) (hfin : ∫⁻ x, j x * ‖f (T x)‖ₑ ∂ρ ≠ ∞) :
    (∀ᵐ y ∂σ, f y ≠ 0 → N y < ∞) ∧ Integrable (fun y => (N y).toReal • f y) σ ∧
      ∫ x, (j x).toReal • f (T x) ∂ρ = ∫ y, (N y).toReal • f y ∂σ := by
  have hσ : ∫⁻ y, N y * ‖f y‖ₑ ∂σ ≠ ∞ := by
    rwa [← lintegral_transfer hT hj hN.aemeasurable h hf.enorm]
  have hlt : ∀ᵐ y ∂σ, N y * ‖f y‖ₑ < ∞ := ae_lt_top' (hN.aemeasurable.mul hf.enorm) hσ
  have hae : ∀ᵐ y ∂σ, f y ≠ 0 → N y < ∞ := by
    filter_upwards [hlt] with y hy hne
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_mul (enorm_ne_zero.2 hne)] at hy
    exact lt_irrefl _ hy
  refine ⟨hae, ⟨hN.ennreal_toReal.aestronglyMeasurable.smul hf, ?_⟩, ?_⟩
  · refine hasFiniteIntegral_iff_enorm.2 (lt_of_le_of_lt (lintegral_mono fun y => ?_) hσ.lt_top)
    rw [enorm_smul, Real.enorm_eq_ofReal ENNReal.toReal_nonneg]
    exact mul_le_mul' ENNReal.ofReal_toReal_le le_rfl
  have hT' : AEMeasurable T (ρ.withDensity j) := hT.mono_ac (withDensity_absolutelyContinuous ρ j)
  have hmap := map_withDensity hT hj hN.aemeasurable h
  have hf' : AEStronglyMeasurable f ((ρ.withDensity j).map T) := by
    rw [hmap]
    exact hf.mono_ac (withDensity_absolutelyContinuous σ N)
  have hs : MeasurableSet {y | N y < ∞} := hN measurableSet_Iio
  have h0 : ∀ᵐ y ∂σ.withDensity N, y ∉ {y | N y < ∞} → f y = 0 :=
    (withDensity_absolutelyContinuous σ N).ae_le
      (hae.mono fun y hy hys => by_contra fun hne => hys (hy hne))
  calc ∫ x, (j x).toReal • f (T x) ∂ρ
      = ∫ x, f (T x) ∂ρ.withDensity j :=
        (integral_withDensity_eq_integral_toReal_smul₀ hj hj' _).symm
    _ = ∫ y, f y ∂(ρ.withDensity j).map T := (integral_map hT' hf').symm
    _ = ∫ y, f y ∂σ.withDensity N := by rw [hmap]
    _ = ∫ y in {y | N y < ∞}, f y ∂σ.withDensity N :=
        (setIntegral_eq_integral_of_ae_compl_eq_zero h0).symm
    _ = ∫ y in {y | N y < ∞}, (N y).toReal • f y ∂σ :=
        setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hN.aemeasurable.restrict
          (ae_restrict_of_forall_mem hs fun _ hy => hy) f hs
    _ = ∫ y, (N y).toReal • f y ∂σ :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
          have htop : N y = ∞ := by
            rw [mem_setOf_eq, not_lt, top_le_iff] at hy
            exact hy
          rw [htop, ENNReal.toReal_top, zero_smul]

end QuaternionicCayleyMERigidity.Lib.Taut.Area
