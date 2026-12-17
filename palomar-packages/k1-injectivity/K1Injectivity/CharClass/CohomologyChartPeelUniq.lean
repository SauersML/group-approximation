/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CohomologyChartKunnethClosed
public import K1Injectivity.CharClass.CohomologyChartLowDegree

/-! # One peel: what is determined, and what is not -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Limits TopologicalSpace
open K1Injectivity.Singular
open K1Injectivity.STW59
open K1Injectivity.CharClass.CPn

namespace K1Injectivity.CharClass

noncomputable section

namespace KnCP

variable (U : Type) [TopologicalSpace U] (d : ℕ)

/-! ## 2. The slice through the fibre is constant -/

theorem cpSliceGen_comp_cpPrCP (p : CP (d + 1)) :
    cpSliceGen U (d + 1) p ≫ cpPrCP U d = cmap (ContinuousMap.const U p) := by
  apply TopCat.Hom.ext
  ext x
  rfl

end KnCP

end

end K1Injectivity.CharClass
