/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.Analysis.LIXConnectingMapFullnessTower
public import K1Injectivity.Analysis.LIXLimitAlgebra
public import K1Injectivity.Analysis.LIXSimplicityInstance

/-! # Simplicity of the counterexample algebra, reduced to stage-wise fullness -/

@[expose] public section

-- Some types are compared after unfolding their definitions.
set_option backward.isDefEq.respectTransparency.types false

namespace K1Injectivity

namespace LIX

noncomputable section

attribute [local instance 100000] K1Injectivity.LIX.instSpectralPartialOrder
                                  K1Injectivity.LIX.instSpectralStarOrderedRing

/-- **Simplicity of the counterexample algebra**, reduced to stage-wise fullness of nonzero
elements.  The order instances that `isSimpleCStar_limit_of_ne_zero` needs are discharged here
from `CStarAlgebra.spectralOrder`, so the remaining hypothesis is order-free. -/
theorem lixLimit_isSimpleCStar_of_full
    (hfull : ∀ (k : ℕ) (a : STW59.StageAlgebra k), a ≠ 0 →
      ∃ j, k ≤ j ∧ IsFull (lixTower.climb j k a)) :
    IsSimpleCStar LIXLimit :=
  lixTower.isSimpleCStar_limit_of_ne_zero hfull

/-- **The counterexample algebra is simple.** -/
theorem lixLimit_isSimpleCStar : IsSimpleCStar LIXLimit :=
  lixLimit_isSimpleCStar_of_full fun k a hne =>
    STW59.isFull_climb_of_ne_zero lixTower_succHom k a hne

end

end LIX

end K1Injectivity
