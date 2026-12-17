/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LIXChernSlice
public import K1Injectivity.CharClass.LemmaTwoStepCAbsEquiv

/-! # The marked sphere point, in the transported spelling -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace K1Injectivity.CharClass

open K1Injectivity.STW59

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {dd : Fin ℓ → ℕ}

/-- **The round trip at the marked point.** -/
@[simp] theorem unitVectorsThreeHomeoSphere_symm_apply_negEThree :
    unitVectorsThreeHomeoSphere.symm (unitVectorsThreeHomeoSphere negEThree) = negEThree :=
  unitVectorsThreeHomeoSphere.symm_apply_apply negEThree

end K1Injectivity.CharClass
