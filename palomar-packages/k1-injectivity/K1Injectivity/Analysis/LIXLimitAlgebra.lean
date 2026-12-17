/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.Analysis.LIXConnectingMap
public import K1Injectivity.Analysis.LIXLimitSeparable
public import K1Injectivity.Analysis.LIXLimitWitness
public import K1Injectivity.Analysis.LIXStageAlgebraSeparable

/-! # The counterexample algebra for STW Problem LIX -/

@[expose] public section

-- Some types are compared after unfolding their definitions.
set_option backward.isDefEq.respectTransparency.types false

namespace K1Injectivity

namespace LIX

noncomputable section

/- The stage algebras are subtypes of `C(X_i, CStarMatrix ι ι ℂ)`, and that ambient carries a
*pointwise* `PartialOrder` inherited from `CStarMatrix.instPartialOrder`. It reaches
`STW59.StageAlgebra i` through `Subtype.partialOrder` and shadows the spectral order, so
`StarOrderedRing` — which is stated relative to `CStarAlgebra.spectralOrder` — then fails to
synthesize and `CStarMat 2 (STW59.StageAlgebra k)` is not a `CStarAlgebra`. -/
attribute [local instance 100000] K1Injectivity.LIX.instSpectralPartialOrder
                                  K1Injectivity.LIX.instSpectralStarOrderedRing

example (k : ℕ) : CStarAlgebra (STW59.StageAlgebra k) := inferInstance
example (k : ℕ) : PartialOrder (STW59.StageAlgebra k) := inferInstance
example (k : ℕ) : StarOrderedRing (STW59.StageAlgebra k) := inferInstance
example (k : ℕ) : CStarAlgebra (CStarMat 2 (STW59.StageAlgebra k)) := inferInstance

/-- **The LIX tower**: the stage algebras of `Analysis/LIXStageAlgebra` with the connecting maps
of `Analysis/LIXConnectingMap`.  Unitality is free (`→⋆ₐ[ℂ]` is unital by definition) and
isometry is derived from injectivity, so `STW59.connect_injective` is the only input. -/
def lixTower : CStarTower STW59.StageAlgebra :=
  CStarTower.ofInjective STW59.connect STW59.connect_injective

@[simp] theorem lixTower_succHom (i : ℕ) : lixTower.succHom i = STW59.connect i := rfl

/-- **The counterexample algebra for STW Problem LIX**: the inductive limit of the tower. -/
abbrev LIXLimit : Type := lixTower.Limit

example : CStarAlgebra LIXLimit := inferInstance

example : Nontrivial LIXLimit := inferInstance

/-- **The `K₁`-non-injectivity witness for the counterexample algebra.** -/
theorem lixLimit_hasK1InjWitness {k : ℕ} (u : unitary (STW59.StageAlgebra k))
    (hstage : ∀ (j : ℕ) (hj : k ≤ j),
      unitaryHom (lixTower.climbHom hj) u ∉ unitaryComponentOne (STW59.StageAlgebra j))
    (hdiag : diagOne u ∈ unitaryComponentOne (CStarMat 2 (STW59.StageAlgebra k))) :
    HasK1InjWitness LIXLimit :=
  CStarTower.hasK1InjWitness_limit lixTower u hstage hdiag

/-! ### Separability -/

theorem lixLimit_separableSpace : TopologicalSpace.SeparableSpace LIXLimit := inferInstance

end

end LIX

end K1Injectivity
