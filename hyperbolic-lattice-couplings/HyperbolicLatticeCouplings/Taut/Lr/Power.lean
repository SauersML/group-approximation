/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Lr.Average
public import HyperbolicLatticeCouplings.Taut.Lr.Functional
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpOrder

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Powers of numbers, and averages as integrals

Two facts on powers `a ^ r` of numbers `a ≥ 0`, and the measure with the density `p` on a group. If
`p` has the integral 1, this is a probability measure (`isProbabilityMeasure_density`), and an
average with the weights `p` is an integral for it (`integral_density`).
-/

@[expose] public section

open Filter MeasureTheory Topology

noncomputable section

namespace HyperbolicLatticeCouplings.Lib.Taut.Lr

/-! ### Powers of numbers -/

section Numbers

variable {a b r : ℝ}

theorem rpow_half_sq (ha : 0 ≤ a) : (a ^ (r / 2)) ^ 2 = a ^ r := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
  congr 1
  push_cast
  ring

theorem abs_rpow_sub_le (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 1 ≤ r) :
    |a ^ r - b ^ r| ≤ r * ((a + b) ^ (r - 1) * |a - b|) := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := fun x : ℝ => x ^ r)
    (f' := fun x => r * x ^ (r - 1)) (s := Set.Icc 0 (a + b)) (x := b) (y := a)
    (C := r * (a + b) ^ (r - 1))
    (fun x _ => (Real.hasDerivAt_rpow_const (Or.inr hr)).hasDerivWithinAt)
    (fun x hx => by
      rw [Real.norm_of_nonneg (mul_nonneg hr0 (Real.rpow_nonneg hx.1 _))]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1 hx.2 (sub_nonneg.2 hr)) hr0)
    (convex_Icc _ _) ⟨hb, by linarith⟩ ⟨ha, by linarith⟩
  rw [← mul_assoc]
  exact h

end Numbers

/-! ### Averages -/

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [BorelSpace G] {μ : Measure G}
  [μ.IsHaarMeasure] {p : G → ℝ}

/-- The measure with the density `p`. -/
def density (μ : Measure G) (p : G → ℝ) : Measure G :=
  μ.withDensity fun k => ((p k).toNNReal : ENNReal)

theorem isProbabilityMeasure_density (hp : Continuous p) (hc : HasCompactSupport p)
    (h0 : ∀ g, 0 ≤ p g) (hp1 : ∫ k, p k ∂μ = 1) : IsProbabilityMeasure (density μ p) := by
  refine ⟨?_⟩
  rw [density, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change ∫⁻ k, ENNReal.ofReal (p k) ∂μ = 1
  rw [← ofReal_integral_eq_lintegral_ofReal (hp.integrable_of_hasCompactSupport hc)
    (ae_of_all _ h0), hp1, ENNReal.ofReal_one]

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem toNNReal_smul (h0 : ∀ g, 0 ≤ p g) (k : G) (v : B) : (p k).toNNReal • v = p k • v := by
  rw [NNReal.smul_def, Real.coe_toNNReal _ (h0 k)]

theorem integral_density (hp : Continuous p) (h0 : ∀ g, 0 ≤ p g) (v : G → B) :
    ∫ k, v k ∂density μ p = ∫ k, p k • v k ∂μ := by
  rw [density, integral_withDensity_eq_integral_smul hp.measurable.real_toNNReal]
  exact integral_congr_ae (ae_of_all _ fun k => toNNReal_smul h0 k (v k))

theorem integrable_density (hp : Continuous p) (h0 : ∀ g, 0 ≤ p g) {v : G → B}
    (hv : Integrable (fun k => p k • v k) μ) : Integrable v (density μ p) := by
  rw [density, integrable_withDensity_iff_integrable_smul hp.measurable.real_toNNReal]
  exact hv.congr (ae_of_all _ fun k => (toNNReal_smul h0 k (v k)).symm)

end HyperbolicLatticeCouplings.Lib.Taut.Lr
