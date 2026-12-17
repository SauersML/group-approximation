/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.SteenrodFourfoldBTransport

/-! # The surviving family is the inner swap of `B` -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open K1Injectivity.Singular

namespace K1Injectivity
namespace CharClass
namespace Steenrod

noncomputable section

/-- The inner swap acts on a totalised decomposable one block at a time. -/
theorem tenHom_swapHom_padFour (X : TopCat.{0}) (k a b : ℕ)
    (u : PairIdx X a →₀ ZMod 2) (v : PairIdx X b →₀ ZMod 2) :
    innerSwapFour X k (padFour X k a b u v)
      = padFour X k a b (swapEnd X a u) (swapEnd X b v) := by
  by_cases h : a + b = k
  · rw [padFour_of_eq h, padFour_of_eq h]
    exact tenHom_tenElt (swapHom (singFreeCx X)) (swapHom (singFreeCx X)) k a b h u v
  · rw [padFour_of_ne h, padFour_of_ne h]
    exact map_zero (innerSwapFour X k)

/-- A swap on top of a power of the generator is the next power, because the
generator acts by the swap. -/
theorem swapEnd_smul_pow (X : TopCat.{0}) (m p : ℕ)
    (w : PairIdx X m →₀ ZMod 2) :
    swapEnd X m ((groupRingGen ^ p) • w) = (groupRingGen ^ (p + 1)) • w := by
  rw [← groupRingGen_smul X m ((groupRingGen ^ p) • w), ← mul_smul, ← pow_succ']

end

end Steenrod
end CharClass
end K1Injectivity
