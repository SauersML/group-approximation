/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.Analysis.LIXEndpointStatement
public import K1Injectivity.Analysis.LIXLimitMatrixTransport

/-! # Packaging the inductive limit's witness for its endpoint consumer -/

@[expose] public section

-- Some types are compared after unfolding their definitions.
set_option backward.isDefEq.respectTransparency.types false

namespace K1Injectivity

namespace LIX

namespace CStarTower

universe u

variable {A : ℕ → Type u} [∀ n, CStarAlgebra (A n)]

attribute [local instance] K1Injectivity.LIX.instSpectralPartialOrder
                            K1Injectivity.LIX.instSpectralStarOrderedRing

/-! ### The witness, packaged as `HasK1InjWitness` -/

/-- **The LIX witness of the inductive limit, packaged exactly as `HasK1InjWitness`.** -/
theorem hasK1InjWitness_limit (T : CStarTower A) {k : ℕ} (u : unitary (A k))
    (hstage : ∀ (j : ℕ) (hj : k ≤ j),
      unitaryHom (T.climbHom hj) u ∉ unitaryComponentOne (A j))
    (hdiag : diagOne u ∈ unitaryComponentOne (CStarMat 2 (A k))) :
    HasK1InjWitness T.Limit :=
  T.exists_unitary_witness u hstage hdiag

end CStarTower

end LIX

end K1Injectivity
