/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CohomologyAssoc
public import K1Injectivity.CharClass.CohomologyBridge
public import K1Injectivity.CharClass.CohomologyDegreeZero
public import K1Injectivity.CharClass.CohomologyKunnethParity
public import K1Injectivity.CharClass.LerayHirschCover
public import K1Injectivity.CharClass.LerayHirschTransport
public import K1Injectivity.CharClass.ProjectiveSpaceComputation
public import K1Injectivity.CharClass.ProjectiveSpaceCover
public import K1Injectivity.CharClass.ProjectiveSpaceRing

/-! # The intersection of the projective cover carries no even classes -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass
namespace CPn

open CategoryTheory

noncomputable section

/-- Every class on the intersection outside degrees `0` and `2d+1` vanishes. -/
theorem eq_zero_interSpace (d k : ℕ) (hk0 : k ≠ 0) (hk : k ≠ 2 * d + 1)
    (a : Hmod2 (interSpace d) k) : a = 0 :=
  (hasSphereCohomology_interSpace d).2.2 k hk0 hk a

/-- **Every degree-two class on the intersection vanishes**, since an odd sphere has
none.  This is what kills the tautological class there. -/
theorem eq_zero_interSpace_two (d : ℕ) (a : Hmod2 (interSpace d) 2) : a = 0 :=
  eq_zero_interSpace d 2 (by omega) (by omega) a

end

end CPn
end CharClass
end K1Injectivity
