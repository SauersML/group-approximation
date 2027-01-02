/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The Gaussian shift is symmetric for Lebesgue measure

`∫ f (v) E g (v + c Z) dv = ∫ E f (w + c Z) g (w) dw` for a centred Gaussian `Z`: Brownian motion
started from Lebesgue measure can be reversed.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace FiniteRangeExclusion.Tasep

theorem integral_gaussianReal_neg (v : ℝ≥0) (F : ℝ → ℝ) :
    ∫ z, F (-z) ∂(gaussianReal 0 v) = ∫ z, F z ∂(gaussianReal 0 v) := by
  have h := gaussianReal_map_neg (μ := 0) (v := v)
  rw [neg_zero] at h
  conv_rhs => rw [← h]
  exact ((MeasurableEquiv.neg ℝ).measurableEmbedding.integral_map F).symm

theorem integral_mul_gaussianShift (s : ℝ≥0) (c : ℝ) (f g : ℝ → ℝ)
    (h1 : Integrable (fun p : ℝ × ℝ => f p.1 * g (p.1 + c * p.2))
      (volume.prod (gaussianReal 0 s)))
    (h2 : Integrable (fun p : ℝ × ℝ => f (p.1 - c * p.2) * g p.1)
      (volume.prod (gaussianReal 0 s))) :
    ∫ v, f v * ∫ z, g (v + c * z) ∂(gaussianReal 0 s)
      = ∫ w, (∫ z, f (w + c * z) ∂(gaussianReal 0 s)) * g w := by
  have e1 : ∫ v, f v * ∫ z, g (v + c * z) ∂(gaussianReal 0 s)
      = ∫ v, ∫ z, f v * g (v + c * z) ∂(gaussianReal 0 s) :=
    integral_congr_ae (ae_of_all _ fun v => (integral_const_mul _ _).symm)
  have e2 : ∫ z, ∫ v, f v * g (v + c * z) ∂(volume : Measure ℝ) ∂(gaussianReal 0 s)
      = ∫ z, ∫ w, f (w - c * z) * g w ∂(volume : Measure ℝ) ∂(gaussianReal 0 s) := by
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have := integral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun w => f (w - c * z) * g w) (c * z)
    simpa only [add_sub_cancel_right] using this
  have e3 : ∀ w : ℝ, ∫ z, f (w - c * z) * g w ∂(gaussianReal 0 s)
      = (∫ z, f (w + c * z) ∂(gaussianReal 0 s)) * g w := by
    intro w
    rw [integral_mul_const, ← integral_gaussianReal_neg s fun z => f (w + c * z)]
    congr 2
    funext z
    rw [mul_neg, ← sub_eq_add_neg]
  rw [e1, integral_integral_swap h1, e2, ← integral_integral_swap h2]
  exact integral_congr_ae (ae_of_all _ e3)

end FiniteRangeExclusion.Tasep
