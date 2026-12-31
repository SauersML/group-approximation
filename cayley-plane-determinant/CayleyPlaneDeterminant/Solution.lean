/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CayleyPlaneDeterminant.Proof

/-!
# The theorem of `CayleyPlaneDeterminant/Challenge.lean`
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory

namespace CayleyPlaneDeterminant

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Inequality (15) for the Cayley hyperbolic plane**: `det((Ĥ - H)/(d - 1)) ≥ det(H)` with
`d = 8`, for every probability measure and every measurable family `w` of unit vectors. -/
theorem det_lineAverage_le (μ : Measure Ω) [IsProbabilityMeasure μ] (w : Ω → Tangent)
    (hw : AEStronglyMeasurable w μ) (hunit : ∀ᵐ θ ∂μ, ‖w θ‖ = 1) :
    (lineAverage μ w).det ≤
      ((1 / (8 - 1) : ℝ) • (cayleyAverage μ w - lineAverage μ w)).det := by
  rw [average_eq μ w hw hunit]
  exact det_le_det_mix _ (isSymmetric_lineAverage μ w hw hunit)
    (lineAverage_nonneg μ w hw hunit)

end CayleyPlaneDeterminant
