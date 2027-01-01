/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Model.Boost
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# One chart for hyperbolic space: all of `K ^ n`

`chart y = y / √(1 + |y|²)` maps `V K n = K ^ n` onto the unit ball. All integrals and derivatives of
maps of the hyperbolic space are taken in this chart, so that no boundary of a domain occurs.

`frame y` is an orthonormal frame at the point `chart y`: the derivative at `y` of the chart followed by
the motion that takes `chart y` to the centre. The length of a tangent vector `v` at `y` is
`‖frame y v‖`.
-/

set_option autoImplicit false

@[expose] public section

namespace QuaternionicCayleyMERigidity.Lib.Taut

section Chart

variable {K : Type*} [NormedDivisionRing K] [InnerProductSpace ℝ K] {n : ℕ}

/-- The chart: all of `K ^ n` is mapped onto hyperbolic space by `y ↦ y / √(1 + |y|²)`. -/
noncomputable def chart : V K n ≃ₜ Hyp K n :=
  (Homeomorph.unitBall : V K n ≃ₜ Metric.ball (0 : V K n) 1)

theorem val_chart (y : V K n) : (chart y : V K n) = (√(1 + ‖y‖ ^ 2))⁻¹ • y := rfl

theorem chart_zero : chart (0 : V K n) = 0 :=
  Hyp.ext (by rw [val_chart, smul_zero, Hyp.val_zero])

/-- The chart is smooth as a map to `K ^ n`. -/
theorem contDiff_val_chart {k : WithTop ℕ∞} : ContDiff ℝ k fun y : V K n => (chart y : V K n) := by
  have h : ∀ y : V K n, (0 : ℝ) < 1 + ‖y‖ ^ 2 := fun y => by positivity
  have h1 : ContDiff ℝ k fun y : V K n => (√(1 + ‖y‖ ^ 2))⁻¹ :=
    ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun y => (h y).ne').inv
      fun y => Real.sqrt_ne_zero'.mpr (h y)
  exact h1.smul contDiff_id

variable [StarRing K] [IsHypScalar K]

/-- The orthonormal frame at the point `chart y`. -/
noncomputable def frame (y : V K n) : V K n →L[ℝ] V K n :=
  fderiv ℝ (fun z : V K n => (((boost (chart y))⁻¹ • chart z : Hyp K n) : V K n)) y

namespace ChartAction

/-- The group of the hyperbolic form acts on `K ^ n` through the chart. -/
noncomputable scoped instance instMulAction : MulAction (hypGroup K n) (V K n) where
  smul g y := chart.symm (g • chart y)
  one_smul y := by
    change chart.symm ((1 : hypGroup K n) • chart y) = y
    rw [one_smul, Homeomorph.symm_apply_apply]
  mul_smul g h y := by
    change chart.symm ((g * h) • chart y) = chart.symm (g • chart (chart.symm (h • chart y)))
    rw [Homeomorph.apply_symm_apply, mul_smul]

end ChartAction

open scoped ChartAction in
theorem chart_smul (g : hypGroup K n) (y : V K n) : chart (g • y) = g • chart y :=
  chart.apply_symm_apply _

end Chart

end QuaternionicCayleyMERigidity.Lib.Taut
