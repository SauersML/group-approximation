/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.ProjectiveSpaceRing

/-! # Gysin from Leray–Hirsch, above the hypothesis -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass

open CategoryTheory

noncomputable section

/-! ## The ring of a space carrying such data -/

/-- **The cup powers of the Euler class never vanish**, in the range where the
Gysin data exists.  Same walk up the even degrees as `cupPowE_ne_zero`, but
taking the bijectivity directly rather than through a `GysinSequence`. -/
theorem cupPowE_ne_zero_of_bijective {X : TopCat.{0}} {e : Hmod2 X 2} (N : ℕ)
    (hbij : ∀ m : ℕ, m < N → Function.Bijective (cupRightE e (2 * m)))
    (hone : (one X) ≠ 0) {m : ℕ} (hm : m ≤ N) : cupPowE e m ≠ 0 := by
  induction m with
  | zero => simpa using hone
  | succ m ih =>
    have hmN : m < N := by omega
    intro hcontra
    have hzero : cupPowE e m = 0 := by
      refine (hbij m hmN).1 ?_
      rw [cupRightE_cupPowE, hcontra, map_zero]
    exact ih (by omega) hzero

end

end CharClass
end K1Injectivity
