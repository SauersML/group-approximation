/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CohomologyChartRankTwoInterface
public import K1Injectivity.CharClass.LerayHirschRankTwo

/-! # Rank-two Leray–Hirsch for a trivial `ℂP^1`-bundle -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass
namespace LH

open CategoryTheory

noncomputable section

/-- **Rank-two Leray–Hirsch for the trivial `ℂP^1`-bundle over an arbitrary base.**
The powers `1, ξ` of the tautological class are a basis of the cohomology of the
product over that of the base, in every degree. -/
theorem bijective_lhSum_cpProd (U : Type) [TopologicalSpace U] (n : ℕ) :
    Function.Bijective (lhSum (KnCP.cpPrU U 0) (KnCP.cpTaut U) 2 n) :=
  bijective_lhSum_two (KnCP.cpPrU U 0) (KnCP.cpTaut U)
    (KnCP.lhLow U) (KnCP.lhSurj U) (KnCP.lhUniq U) n

end

end LH
end CharClass
end K1Injectivity
