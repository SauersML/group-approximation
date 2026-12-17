/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LIXHclass
public import K1Injectivity.CharClass.LIXHsq
public import K1Injectivity.CharClass.LIXResFibre
public import K1Injectivity.CharClass.LIXStepCOddWired
public import K1Injectivity.CharClass.LemmaTwoOddNonvanishing
public import K1Injectivity.CharClass.LemmaTwoTopClass

/-! # `LIXStepCOddWired` and `LemmaTwoOddNonvanishing`, threaded into one theorem -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace K1Injectivity.CharClass

open scoped Matrix
open CategoryTheory
open K1Injectivity.STW59
open K1Injectivity.Singular

set_option linter.unusedSectionVars false

/-- **`LIX.LemmaTwoHolds`, unconditionally.** -/
theorem lemmaTwoHolds : LIX.LemmaTwoHolds :=
  lemmaTwoHolds_of_oddNonvanishing fun j G hGc hGu hGe =>
    stepC_of_chain (lixChern (LIX.lixDD j))
      (fun _G' hGc' hGu' hGe' =>
        lix_topClass_ne_zero_of_three (LIX.lixDD_pos j) hGc' hGu' hGe'
          (lixHsq hGc' hGu' hGe') (injective_lixRes hGc' hGu')
          (lixHclass hGc' hGu' (continuous_mappingTorus_lix hGc')
            (isStarProjection_mappingTorus_lix hGu')))
      G hGc hGu hGe

end K1Injectivity.CharClass
