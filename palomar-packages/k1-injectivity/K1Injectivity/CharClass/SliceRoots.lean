/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.SliceSplitV
public import K1Injectivity.CharClass.SliceTrivialEuler

/-! # The roots of `V`, named -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass

open K1Injectivity.STW59
open K1Injectivity.CharClass.Bundle
open K1Injectivity.CharClass.CPn
open K1Injectivity.CharClass.LH

noncomputable section

variable {ℓ : ℕ} {dd : Fin ℓ → ℕ}

/-- **The constant summands contribute a root of zero.**  Their line does not
depend on the base point at all. -/
theorem lineEulerOf_vLineY_inl (dd : Fin ℓ → ℕ) (i : Fin 3) :
    lineEulerOf (vLineYBundle (Sum.inl i : Fin 3 ⊕ HBlk dd))
        (fun y => trace_vLineY (Sum.inl i) y) = 0 :=
  lineEulerOf_const _ _ (fun _ _ => rfl)

end

end CharClass
end K1Injectivity
