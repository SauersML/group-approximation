/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.SteenrodFourfoldBCancel

/-! # The edge bidegrees of the assembly -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open K1Injectivity.Singular

namespace K1Injectivity
namespace CharClass
namespace Steenrod

noncomputable section

/-- The left block vanishes when its degree is zero, even when that is known only
propositionally. -/
theorem padFourL_eq_zero_of_front {X : TopCat.{0}} {k a b : ℕ} (h : a = 0)
    (u : PairIdx X a →₀ ZMod 2) (v : PairIdx X b →₀ ZMod 2) :
    padFourL X k a b u v = 0 := by
  subst h
  exact padFourL_zero_deg X k b u v

/-- The right block vanishes when its degree is zero. -/
theorem padFourR_eq_zero_of_back {X : TopCat.{0}} {k a b : ℕ} (h : b = 0)
    (u : PairIdx X a →₀ ZMod 2) (v : PairIdx X b →₀ ZMod 2) :
    padFourR X k a b u v = 0 := by
  subst h
  exact padFourR_zero_deg X k a u v

end

end Steenrod
end CharClass
end K1Injectivity
