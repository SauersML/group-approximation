/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.ChernEulerBundle
public import K1Injectivity.CharClass.CohomologyAssoc
public import K1Injectivity.CharClass.CohomologyBridge
public import K1Injectivity.CharClass.CohomologyDegreeZero
public import K1Injectivity.CharClass.CohomologyKunnethParity
public import K1Injectivity.CharClass.LerayHirschCover
public import K1Injectivity.CharClass.LerayHirschTransport
public import K1Injectivity.CharClass.ProjectiveSpaceComputation
public import K1Injectivity.CharClass.ProjectiveSpaceCover
public import K1Injectivity.CharClass.ProjectiveSpaceRing
public import K1Injectivity.CharClass.SteenrodTotal

/-! # `Sq¹` kills the Euler class of a line bundle -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass
namespace CPn

open CategoryTheory

noncomputable section

/-- Every class of `ℂP^d` in a degree that is not twice something at most `d`
vanishes.  Stated at an arbitrary degree so that a caller whose degree is written
as a sum never triggers a unification of that sum with a literal. -/
theorem eq_zero_CP_of_ne (d k : ℕ) (hk : ∀ n : ℕ, n ≤ d → k ≠ 2 * n)
    (a : Hmod2 (CPtop d) k) : a = 0 :=
  (hasCPCohomology_CP d).2 k hk a

/-- **`Sq¹` kills a degree-two class pulled back from a projective space.**  The
square lands in degree three there, and that group is zero. -/
theorem sq_one_pull_eq_zero {F : TopCat.{0}} {d : ℕ} (g : F ⟶ CPtop d)
    (h : Hmod2 (CPtop d) 2) : Sq 1 (pull g 2 h) = 0 := by
  rw [Steenrod.Sq_pull g 1 2 h,
    eq_zero_CP_of_ne d (1 + 2) (fun n _ => by omega) (Sq 1 h), pull_zero]

end

end CPn
end CharClass
end K1Injectivity
