/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LIXSectionDeriv

/-! # The local homeomorphism at the zero -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace K1Injectivity.CharClass

open scoped Matrix
open K1Injectivity.STW59

set_option linter.unusedSectionVars false

/-! ## 1. The section vanishes at the chart origin -/

/-- The chart is centred at the zero: at `w = 0` and `u = 0` the trivial block of the
section is `(1/2) e₃ + (1/2) (−e₃) = 0`. -/
theorem trivialBlockChart_zero : trivialBlockChart 0 0 = (0 : Fin 3 → ℂ) := by
  funext i
  show ((1 - (1 + (0 : ℝ)) / 2 : ℝ) : ℂ) * eThree i
      + (((1 + (0 : ℝ)) / 2 : ℝ) : ℂ) * sphereChartVec 0 i = 0
  rw [show sphereChartVec 0 i = -eThree i from congrFun sphereChartVec_zero i]
  push_cast
  ring

/-! ## 2. The local homeomorphism -/

/-- **The local homeomorphism at the zero.**  The inverse function theorem applied to the
section's trivial block, read in the charts, whose derivative there is the continuous
linear equivalence `eulerContinuousLinearEquiv`. -/
def eulerLocalHomeo : OpenPartialHomeomorph ChartSrc (Fin 3 → ℂ) :=
  hasStrictFDerivAt_trivialBlockChart.toOpenPartialHomeomorph
    (fun p : ChartSrc => trivialBlockChart p.1 p.2)

theorem eulerLocalHomeo_coe :
    (eulerLocalHomeo : ChartSrc → (Fin 3 → ℂ)) = fun p => trivialBlockChart p.1 p.2 :=
  hasStrictFDerivAt_trivialBlockChart.toOpenPartialHomeomorph_coe

/-- The zero is in the source. -/
theorem zero_mem_eulerLocalHomeo_source : (0 : ChartSrc) ∈ eulerLocalHomeo.source :=
  hasStrictFDerivAt_trivialBlockChart.mem_toOpenPartialHomeomorph_source

/-- The chart carries the zero to the origin. -/
theorem eulerLocalHomeo_zero : eulerLocalHomeo (0 : ChartSrc) = (0 : Fin 3 → ℂ) := by
  rw [show eulerLocalHomeo (0 : ChartSrc)
      = (fun p : ChartSrc => trivialBlockChart p.1 p.2) 0 from
    congrFun eulerLocalHomeo_coe 0]
  exact trivialBlockChart_zero

/-! ## 3. The degree index -/

variable {ℓ : ℕ}

/-- **The top degree of `N = S¹ × S⁵ × ∏ⱼ ℂP^{dⱼ}`**, `1 + 5 + 2 ∑ⱼ dⱼ`. -/
def lixTopDegree (dd : Fin ℓ → ℕ) : ℕ := 2 * (∑ j, dd j) + 6

/-- The degree really is twice the rank of `V`, which `LemmaTwoParity.trace_Vmat`
computes as `(∑ⱼ dⱼ) + 3`. -/
theorem lixTopDegree_eq_two_mul_rank (dd : Fin ℓ → ℕ) :
    lixTopDegree dd = 2 * ((∑ j, dd j) + 3) := by
  rw [lixTopDegree]
  ring

end K1Injectivity.CharClass
