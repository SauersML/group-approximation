/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LemmaTwoStatement

/-! # Lemma 2 in the `C(M, ℂ)`-matrix vocabulary -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace K1Injectivity.CharClass

open scoped Matrix
open K1Injectivity.STW59

set_option linter.unusedSectionVars false

/-! ## 2. The two complements are continuous -/

variable {ℓ : ℕ} {dd : Fin ℓ → ℕ}

theorem continuous_eProj : Continuous (eProj (dd := dd)) := continuous_const

theorem continuous_EHmat : Continuous (EHmat (dd := dd)) :=
  continuous_Vmat.sub continuous_eProj

end K1Injectivity.CharClass
