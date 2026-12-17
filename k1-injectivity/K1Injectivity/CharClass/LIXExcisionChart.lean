/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LIXBaseChartHomeo
public import K1Injectivity.CharClass.RelativeLocal
public import K1Injectivity.CharClass.RelativeLocalModel

/-! # Excision at the section's zero -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace K1Injectivity.CharClass

open Set CategoryTheory
open K1Injectivity.STW59

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {dd : Fin ℓ → ℕ}

/-! ## 1. The ambient is `T1` -/

instance instT1SpaceLixN (dd : Fin ℓ → ℕ) : T1Space ↥(lixN dd) :=
  inferInstanceAs (T1Space (↥sphereOne × baseM dd))

end K1Injectivity.CharClass
