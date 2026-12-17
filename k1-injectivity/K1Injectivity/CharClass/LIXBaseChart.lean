/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LIXCircleChart
public import K1Injectivity.CharClass.LIXProjectiveBaseChart
public import K1Injectivity.CharClass.LIXSphereChart
public import K1Injectivity.CharClass.LemmaTwoStepC

/-! # The base chart, assembled -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace K1Injectivity.CharClass

open K1Injectivity.STW59

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {dd : Fin ℓ → ℕ}

/-! ## 1. The circle chart at the origin -/

theorem circChartFun_zero : circChartFun 0 = southPole := by
  refine Subtype.ext ?_
  show circChartVec (circClamp 0) = _
  have h0 : circClamp (0 : ℝ) = 0 := by
    rw [circClamp]
    norm_num
  rw [h0]
  apply WithLp.ofLp_injective
  funext i
  fin_cases i
  · simp [circChartVec, southPole]
  · show -Real.sqrt (1 - (0:ℝ) ^ 2) = _
    norm_num [southPole]

/-! ## 2. The base chart -/

/-- **The base chart**: chart coordinates to a neighbourhood of the section's zero. -/
def lixBaseChartFun (dd : Fin ℓ → ℕ)
    (p : ChartSrc × (∀ j : Fin ℓ, Fin (dd j) → ℂ)) : ↥sphereOne × baseM dd :=
  (circChartFun p.1.2, (sphereChartFun p.1.1, cpBaseChartFun dd p.2))

theorem continuous_lixBaseChartFun : Continuous (lixBaseChartFun dd) := by
  refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
  · exact continuous_circChartFun.comp (continuous_snd.comp continuous_fst)
  · exact continuous_sphereChartFun.comp (continuous_fst.comp continuous_fst)
  · exact continuous_cpBaseChartFun.comp continuous_snd

/-- **The origin of the chart is the section's zero.** -/
theorem lixBaseChartFun_zero :
    lixBaseChartFun dd (0 : ChartSrc × (∀ j : Fin ℓ, Fin (dd j) → ℂ)) = lixZero dd := by
  show (circChartFun 0, (sphereChartFun 0, cpBaseChartFun dd 0)) = _
  rw [circChartFun_zero, sphereChartFun_zero, cpBaseChartFun_zero]
  rfl

end K1Injectivity.CharClass
