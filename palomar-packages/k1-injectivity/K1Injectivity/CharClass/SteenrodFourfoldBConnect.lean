/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.SteenrodFourfoldBReindex

/-! # Connecting the named families to the differentiated sum -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open K1Injectivity.Singular

namespace K1Injectivity
namespace CharClass
namespace Steenrod

noncomputable section

/-- A power of the generator on top of a swap is the next power, because the
generator acts by the swap. -/
theorem smul_pow_swapEnd (X : TopCat.{0}) (m p : ℕ) (w : PairIdx X m →₀ ZMod 2) :
    (groupRingGen ^ p) • (swapEnd X m w) = (groupRingGen ^ (p + 1)) • w := by
  rw [← groupRingGen_smul X m w, ← mul_smul, ← pow_succ]

/-- The left block expands into its three pieces. -/
theorem padFour_split3_left (X : TopCat.{0}) (k a b : ℕ)
    (u₁ u₂ u₃ : PairIdx X a →₀ ZMod 2) (v : PairIdx X b →₀ ZMod 2) :
    padFour X k a b (u₁ + u₂ + u₃) v
      = padFour X k a b u₁ v + padFour X k a b u₂ v + padFour X k a b u₃ v := by
  rw [padFour_add_left, padFour_add_left]

/-- The right block expands into its three pieces, the generator power
distributing over them first. -/
theorem padFour_split3_right (X : TopCat.{0}) (k a b p : ℕ)
    (u : PairIdx X a →₀ ZMod 2) (v₁ v₂ v₃ : PairIdx X b →₀ ZMod 2) :
    padFour X k a b u ((groupRingGen ^ p) • (v₁ + v₂ + v₃))
      = padFour X k a b u ((groupRingGen ^ p) • v₁)
        + padFour X k a b u ((groupRingGen ^ p) • v₂)
        + padFour X k a b u ((groupRingGen ^ p) • v₃) := by
  rw [smul_add, smul_add, padFour_add_right, padFour_add_right]

end

end Steenrod
end CharClass
end K1Injectivity
