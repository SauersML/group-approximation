/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LIXLocalPair
public import K1Injectivity.CharClass.RelativeProdContractible

/-! # The local-model identification, unconditional -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace K1Injectivity.CharClass

open CategoryTheory
open K1Injectivity.STW59

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {dd : Fin ℓ → ℕ} {G : baseM dd → Matrix (VIdx dd) (VIdx dd) ℂ}

/-- The section's zero, as a point of the contractible neighbourhood. -/
def lixZeroInBall (hGc : Continuous G) (hGu : ∀ m, IsCornerUnitary (Vmat m) (G m)) :
    ↥(lixTrivBall hGc hGu) :=
  ⟨lixZero dd, lixZero_mem_lixBaseBall _ _ _⟩

theorem two_le_two_mul_lixRank (dd : Fin ℓ → ℕ) : 2 ≤ 2 * lixRank dd := by
  have h : 3 ≤ lixRank dd := by
    rw [lixRank]
    omega
  omega

/-- **The identification with the local model, unconditional.** -/
def lixLocalPairIsoClosed (hGc : Continuous G)
    (hGu : ∀ m, IsCornerUnitary (Vmat m) (G m)) :
    relCohomology (ZMod 2)
        (TopCat.of (Bundle.Total
          ((lixBundle G hGc hGu).restrictTo (lixTrivBall hGc hGu))))
        {w : Bundle.Total ((lixBundle G hGc hGu).restrictTo (lixTrivBall hGc hGu)) |
          (w : ↥(lixTrivBall hGc hGu) × (VIdx dd ⊕ VIdx dd → ℂ))
            ∈ Bundle.puncturedSet
              ((lixBundle G hGc hGu).restrictTo (lixTrivBall hGc hGu))}
        (2 * lixRank dd)
      ≅ relCohomology (ZMod 2) (TopCat.of (Fin (lixRank dd) → ℂ))
        (puncturedSet (lixRank dd)) (2 * lixRank dd) :=
  lixLocalPairIso hGc hGu (2 * lixRank dd)
    (RelativeSupport.relCohomologyProdIso (contractibleSpace_lixTrivBall hGc hGu)
      (lixZeroInBall hGc hGu) (lixRank dd) (2 * lixRank dd)
      (two_le_two_mul_lixRank dd))

end K1Injectivity.CharClass
