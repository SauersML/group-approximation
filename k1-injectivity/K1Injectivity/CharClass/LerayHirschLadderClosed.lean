/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LerayHirschColSum
public import K1Injectivity.CharClass.LerayHirschLadder

/-! # Leray–Hirsch at general rank, unconditionally -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass
namespace LH

open CategoryTheory

noncomputable section

/-- **The free-module statement, unconditionally.**  Both clauses, at every degree
and every rank, over an arbitrary base. -/
theorem hasFreeTuple_cpProd (U : Type) [TopologicalSpace U] (d : ℕ) (hd : 1 ≤ d + 1) :
    HasFreeTuple (KnCP.cpPrU U d) (pull (KnCP.cpPrCP U d) 2 (cpGen (d + 1) hd)) (d + 2) :=
  fun n =>
    ⟨fun z => exists_freeTuple U d hd n z,
      fun a hside hzero => freeTuple_unique U d hd n a hside hzero⟩

end

end LH
end CharClass
end K1Injectivity
