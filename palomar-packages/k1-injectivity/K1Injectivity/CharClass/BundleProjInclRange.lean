/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.BundleGysinPieces

/-! # Complex vector bundles in the projection model: `P(p)` as a subset of `P(p ⊕ 1)` -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass

open scoped Matrix
open K1Injectivity.STW59

namespace Bundle

section ProjInclRange

variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **`P(p)` is homeomorphic to its image in `P(p ⊕ 1)`.**  A continuous
injection from a compact space to a Hausdorff one. -/
noncomputable def projInclHomeoRange [CompactSpace X] [T2Space X] (p : Bundle X ι) :
    Proj p ≃ₜ ↥(Set.range (projIncl p)) :=
  (isClosedEmbedding_projIncl p).toIsEmbedding.toHomeomorph

omit [DecidableEq ι] in
theorem projInclHomeoRange_coe [CompactSpace X] [T2Space X] (p : Bundle X ι) (z : Proj p) :
    ((projInclHomeoRange p z : Proj p.plusOne)) = projIncl p z := rfl

end ProjInclRange

end Bundle

end CharClass
end K1Injectivity
