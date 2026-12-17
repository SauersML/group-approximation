/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LIXSectionManuscript
public import K1Injectivity.CharClass.ProjectiveSpaceChart

/-! # The projective factor of the base chart -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace K1Injectivity.CharClass

open K1Injectivity.STW59

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {dd : Fin ℓ → ℕ}

/-! ## 1. The bridge -/

/-- **The two `basePoint`s agree.**  Both are `rankOneProj (baseVec d)` with the same
membership proof; they are `def`s rather than `abbrev`s, so this must be stated. -/
theorem basePoint_eq (d : ℕ) : AlgTop.CPn.basePoint d = CPn.basePoint d := rfl

/-! ## 2. The chart over the tower -/

/-- **The projective factor of the base chart.** -/
def cpBaseChartFun (dd : Fin ℓ → ℕ) (z : ∀ j : Fin ℓ, Fin (dd j) → ℂ) : baseY dd :=
  fun j => CPn.chartAt (z j)

theorem continuous_cpBaseChartFun : Continuous (cpBaseChartFun dd) :=
  continuous_pi fun j => CPn.continuous_chartAt.comp (continuous_apply j)

/-- The origin of the chart is the section's zero on this factor. -/
theorem cpBaseChartFun_zero : cpBaseChartFun dd 0 = baseYPoint dd := by
  funext j
  show CPn.chartAt (0 : Fin (dd j) → ℂ) = _
  rw [CPn.chartAt_zero]
  exact (basePoint_eq (dd j)).symm

end K1Injectivity.CharClass
