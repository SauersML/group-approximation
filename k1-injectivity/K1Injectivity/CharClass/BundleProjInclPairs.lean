/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.BundleGysinPieces
public import K1Injectivity.CharClass.BundleProjOver

/-! # Complex vector bundles in the projection model: the restricted hyperplane inclusion -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass

open scoped Matrix
open K1Injectivity.STW59

namespace Bundle

section ProjInclPairs

variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The inclusion is a map of pairs for the complement of the zero section.** -/
theorem projInclOn_mem_notZeroOpensSet_iff (p : Bundle X ι) (U : Set X)
    (w : Proj ((p.restrictTo U).plusOne)) :
    projInclOn p.plusOne U w ∈ notZeroOpensSet p
      ↔ w ∈ notZeroOpensSet (p.restrictTo U) := Iff.rfl

omit [DecidableEq ι] in
/-- **And for the affine chart.**  Note this one needs no decidability: the
chart condition is a single entry, where `zTrace` is the trace of a block and
goes through `blockProj`. -/
theorem projInclOn_mem_chartOpensSet_iff (p : Bundle X ι) (U : Set X)
    (w : Proj ((p.restrictTo U).plusOne)) :
    projInclOn p.plusOne U w ∈ chartOpensSet p
      ↔ w ∈ chartOpensSet (p.restrictTo U) := Iff.rfl

end ProjInclPairs

end Bundle

end CharClass
end K1Injectivity
