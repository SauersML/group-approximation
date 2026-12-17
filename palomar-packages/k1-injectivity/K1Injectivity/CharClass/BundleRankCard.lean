/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.BundleFrame

/-! # The rank is at most the index size -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace K1Injectivity
namespace CharClass
namespace Bundle

open scoped Matrix

noncomputable section

variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The rank is at most the index size**, because the standard frame is an
isometry from the rank into the index type. -/
theorem rank_le_card (q : Bundle X ι) (x : X) : q.rank x ≤ Fintype.card ι := by
  classical
  set W := stdFrame (q.isStarProjection x) (q.rank x) (trace_eq_rank q x) with hW
  have hiso : Wᴴ * W = (1 : Matrix (Fin (q.rank x)) (Fin (q.rank x)) ℂ) :=
    stdFrame_conjTranspose_mul (q.isStarProjection x) (q.rank x) _
  have hinj : Function.Injective (Matrix.mulVecLin W) := by
    rw [← LinearMap.ker_eq_bot]
    refine (Submodule.eq_bot_iff _).mpr fun v hv => ?_
    have h0 : W *ᵥ v = 0 := hv
    have := congrArg (fun u => Wᴴ *ᵥ u) h0
    simpa [Matrix.mulVec_mulVec, hiso] using this
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_fintype_fun_eq_card] using hle

end

end Bundle
end CharClass
end K1Injectivity
