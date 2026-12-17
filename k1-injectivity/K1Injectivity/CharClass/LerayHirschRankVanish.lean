/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LerayHirschTowerSum
public import K1Injectivity.CharClass.ProjectiveSpaceRing

/-! # Column terms above the rank vanish -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass
namespace LH

open CategoryTheory
open K1Injectivity.STW59

noncomputable section

variable (U : Type) [TopologicalSpace U] (d : ℕ)

/-- The powers of the pulled-back generator vanish above the fibre's dimension. -/
theorem cupPowE_pull_cpGen_eq_zero (hd : 1 ≤ d + 1) {i : ℕ} (hi : d + 1 < i) :
    cupPowE (pull (KnCP.cpPrCP U d) 2 (cpGen (d + 1) hd)) i = 0 := by
  rw [← pull_cupPowE, cupPowE_eq_zero_of_gt (cpGen (d + 1) hd) (d + 1)
    (hasCPCohomology_CP (d + 1)) hi, pull_zero]

/-- **Column terms above the rank vanish.**  The coefficient is irrelevant: the power
it multiplies is already zero. -/
theorem lhTerm_eq_zero_of_rank (hd : 1 ≤ d + 1) (n : ℕ) {i : ℕ} (hi : d + 1 < i)
    (c : Hmod2 (TopCat.of U) (n - 2 * i)) :
    lhTerm (KnCP.cpPrU U d) (pull (KnCP.cpPrCP U d) 2 (cpGen (d + 1) hd)) n i c = 0 := by
  by_cases h : 2 * i ≤ n
  · rw [lhTerm_of_le _ _ h c, cupPowE_pull_cpGen_eq_zero U d hd hi, cup_zero, cohCast_zero]
  · rw [lhTerm_of_gt _ _ h c]

end

end LH
end CharClass
end K1Injectivity
