/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LIXVDecomposition
public import K1Injectivity.CharClass.LemmaTwoTopClass
public import K1Injectivity.CharClass.SliceReindex

/-! # The decomposition of `V`, flattened to a range -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity.CharClass

open scoped Matrix
open K1Injectivity.STW59

noncomputable section

variable {ℓ : ℕ} {dd : Fin ℓ → ℕ}

/-- The index of the decomposition has cardinality the rank. -/
theorem card_vIndex (dd : Fin ℓ → ℕ) :
    Fintype.card (Fin 3 ⊕ HBlk dd) = lixRank dd := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, lixRank]
  simp only [Fintype.card_fin]
  omega

/-- The equivalence with a flat range of that size. -/
def vIndexEquiv (dd : Fin ℓ → ℕ) : (Fin 3 ⊕ HBlk dd) ≃ Fin (lixRank dd) :=
  Fintype.equivFinOfCardEq (card_vIndex dd)

end

end K1Injectivity.CharClass
