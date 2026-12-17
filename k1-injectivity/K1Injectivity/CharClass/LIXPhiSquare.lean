/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.BundleFrame
public import K1Injectivity.CharClass.BundleLocal
public import K1Injectivity.CharClass.LIXBaseChartHomeo
public import K1Injectivity.CharClass.LIXBundleModel
public import K1Injectivity.CharClass.LIXFullChart
public import K1Injectivity.CharClass.LIXSliceEquation
public import K1Injectivity.CharClass.LemmaTwoGlue

/-! # The discrepancy map of the odd side's square -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace K1Injectivity.CharClass

open scoped Matrix
open K1Injectivity.STW59

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {dd : Fin ℓ → ℕ} {G : baseM dd → Matrix (VIdx dd) (VIdx dd) ℂ}

/-- The rank at the section's zero, in the form `fibreEquivPi` consumes. -/
theorem trace_mappingTorus_lixZero (_hGu : ∀ m, IsCornerUnitary (Vmat m) (G m)) :
    Matrix.trace (mappingTorus Vmat G circHoriz circHeight (lixZero dd))
      = ((lixRank dd : ℕ) : ℂ) := by
  show Matrix.trace (mappingTorus Vmat G circHoriz circHeight
    (southPole, lixZeroPoint dd)) = _
  rw [trace_mappingTorus_lixSlice G (lixZeroPoint dd)]
  rfl

end K1Injectivity.CharClass
