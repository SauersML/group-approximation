/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.Analysis.LIXConnectingMapPoints
public import K1Injectivity.Analysis.LIXStageAlgebra

/-! # Separability of the stage algebras -/

@[expose] public section

-- Some types are compared after unfolding their definitions.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace STW59

open scoped Matrix ComplexOrder CStarAlgebra

noncomputable section

instance instSecondCountableCStarMatrix (ι : Type*) [Fintype ι] [DecidableEq ι] :
    SecondCountableTopology (CStarMatrix ι ι ℂ) :=
  inferInstanceAs (SecondCountableTopology (Matrix ι ι ℂ))

instance instSecondCountableSectionAlgebra (X : Type*) [TopologicalSpace X]
    [SecondCountableTopology X] [LocallyCompactSpace X] (ι : Type*) [Fintype ι]
    [DecidableEq ι] : SecondCountableTopology (SectionAlgebra X ι) :=
  inferInstanceAs (SecondCountableTopology C(X, CStarMatrix ι ι ℂ))

instance instSecondCountableBaseX (i : ℕ) : SecondCountableTopology (baseX i) :=
  inferInstance

/-- **The stage algebras are separable.**  This is the hypothesis of
`LIX.CStarTower.separableSpace_limit`. -/
instance instSeparableSpaceStageAlgebra (i : ℕ) :
    TopologicalSpace.SeparableSpace (StageAlgebra i) :=
  inferInstance

/-- The family form, for the tower. -/
instance instSeparableSpaceStageAlgebraPi :
    ∀ n : ℕ, TopologicalSpace.SeparableSpace (StageAlgebra n) := fun _ => inferInstance

end

end STW59
end K1Injectivity
