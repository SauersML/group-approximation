/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LerayHirschChartClass
public import K1Injectivity.CharClass.LerayHirschPlusOne

/-! # Leray–Hirsch for the projectivised sum, unconditionally -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace K1Injectivity
namespace CharClass
namespace LH

open CategoryTheory TopologicalSpace
open K1Injectivity.CharClass.Bundle

noncomputable section

variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Leray–Hirsch for `P(L ⊕ 1)`.**  `H^*(P(L ⊕ 1))` is free over `H^*(X)` on
`1` and the Euler class of the tautological line, for any line bundle `L` over any
base.  No compactness: the diagonal cover is indexed by the bundle's own finite
index type. -/
theorem lerayHirschGraded_plusOne_tautEuler [Nonempty ι] (p : Bundle X ι)
    (hp : ∀ x, (p x).trace = 1) :
    LerayHirschGraded (projMap p) (tautEuler p) 2 :=
  lerayHirschGraded_plusOne p hp (tautEuler p) fun i W =>
    pull_chartProdIso_cpTaut p (diagOpen p i ⊓ W)
      (restrictTo_trace p hp _) i (restrictTo_diag p i W)

end

end LH
end CharClass
end K1Injectivity
