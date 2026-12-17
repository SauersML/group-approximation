/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.BundleInvariance
public import K1Injectivity.CharClass.BundleLineTriv
public import K1Injectivity.CharClass.BundleProjOver
public import K1Injectivity.CharClass.LerayHirschChartGeneral

/-! # The chart step for a projectivised bundle, at general rank -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace K1Injectivity
namespace CharClass
namespace LH

open CategoryTheory TopologicalSpace
open K1Injectivity.STW59
open K1Injectivity.CharClass.Bundle

noncomputable section

variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The projection of a projectivised bundle, as a morphism of spaces. -/
abbrev projMapOf (p : Bundle X ι) :
    TopCat.of (Proj p) ⟶ TopCat.of X :=
  cmap (projPi p)

end

end LH
end CharClass
end K1Injectivity
