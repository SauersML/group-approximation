/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.BundleBasic
public import K1Injectivity.CharClass.LemmaTwoTopClass

/-! # The mapping torus as a bundle -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace K1Injectivity.CharClass

open scoped Matrix
open K1Injectivity.STW59

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {dd : Fin ℓ → ℕ}

/-! ## 1. The bundle -/

/-- **The mapping torus `W_g`, as a bundle over `S¹ × S⁵ × ∏ⱼ ℂP^{dⱼ}`.**  The two fields
are `continuous_mappingTorus_lix` and `isStarProjection_mappingTorus_lix`. -/
def lixBundle (G : baseM dd → Matrix (VIdx dd) (VIdx dd) ℂ) (hGc : Continuous G)
    (hGu : ∀ m, IsCornerUnitary (Vmat m) (G m)) :
    Bundle (↥sphereOne × baseM dd) (VIdx dd ⊕ VIdx dd) where
  toFun := mappingTorus Vmat G circHoriz circHeight
  continuous_toFun := continuous_mappingTorus_lix hGc
  isStarProjection_toFun := isStarProjection_mappingTorus_lix hGu

@[simp] theorem coe_lixBundle (G : baseM dd → Matrix (VIdx dd) (VIdx dd) ℂ)
    (hGc : Continuous G) (hGu : ∀ m, IsCornerUnitary (Vmat m) (G m)) :
    ⇑(lixBundle G hGc hGu) = mappingTorus Vmat G circHoriz circHeight := rfl

/-! ## 2. The rank -/

/-- **`rank W_g = rank V`, everywhere.** The mapping torus has the trace of `V` at every point, and `V` has
trace `(∑ⱼ dⱼ) + 3`, which is `lixRank dd`. -/
theorem rank_lixBundle (G : baseM dd → Matrix (VIdx dd) (VIdx dd) ℂ) (hGc : Continuous G)
    (hGu : ∀ m, IsCornerUnitary (Vmat m) (G m)) (p : ↥sphereOne × baseM dd) :
    (lixBundle G hGc hGu).rank p = lixRank dd := by
  have htr : Matrix.trace ((lixBundle G hGc hGu) p) = ((lixRank dd : ℕ) : ℂ) := by
    show Matrix.trace (mappingTorus Vmat G circHoriz circHeight p) = _
    rw [trace_mappingTorus, trace_Vmat]
    rfl
  have h := Bundle.trace_eq_rank (lixBundle G hGc hGu) p
  rw [htr] at h
  exact_mod_cast h.symm

/-- **The fibre dimension of the projectivised sum, derived.** -/
theorem rank_lixBundle_plusOne (G : baseM dd → Matrix (VIdx dd) (VIdx dd) ℂ)
    (hGc : Continuous G) (hGu : ∀ m, IsCornerUnitary (Vmat m) (G m))
    (p : ↥sphereOne × baseM dd) :
    (lixBundle G hGc hGu).plusOne.rank p = lixRank dd + 1 := by
  rw [Bundle.rank_plusOne, rank_lixBundle]

end K1Injectivity.CharClass
