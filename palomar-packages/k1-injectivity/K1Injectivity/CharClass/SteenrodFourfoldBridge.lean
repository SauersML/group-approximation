/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.SteenrodFourfoldBoundary

/-! # The one place the pair complex's differential is named -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open K1Injectivity.Singular

namespace K1Injectivity
namespace CharClass
namespace Steenrod

noncomputable section

/-- The differential of the pair complex, as a `FreeCx`, is the tensor
differential of the singular complex with itself. -/
theorem pairFreeCx_d_eq (X : TopCat.{0}) (a : ℕ) :
    (pairFreeCx X).d a = tensorD (singFreeCx X) (singFreeCx X) a := rfl

/-- **The left half of the Leibniz rule**, with the differentiated factor named
as `dTgt`. -/
theorem padFourL_succ_eq (X : TopCat.{0}) (k a' b : ℕ) (h : a' + 1 + b = k + 1)
    (u : PairIdx X (a' + 1) →₀ ZMod 2) (v : PairIdx X b →₀ ZMod 2) :
    padFourL X k (a' + 1) b u v = padFour X k a' b (dTgt X (ZMod 2) a' u) v := by
  have hab : a' + b = k := by omega
  rw [padFourL_of_eq h, tdL_succ (pairFreeCx X) (pairFreeCx X) k a' b h u v,
    pairFreeCx_d_eq, tensorD_eq_dTgt X a' u]
  exact (padFour_of_eq hab (dTgt X (ZMod 2) a' u) v).symm

/-- **The right half of the Leibniz rule.** -/
theorem padFourR_succ_eq (X : TopCat.{0}) (k a b' : ℕ) (h : a + (b' + 1) = k + 1)
    (u : PairIdx X a →₀ ZMod 2) (v : PairIdx X (b' + 1) →₀ ZMod 2) :
    padFourR X k a (b' + 1) u v = padFour X k a b' u (dTgt X (ZMod 2) b' v) := by
  have hab : a + b' = k := by omega
  rw [padFourR_of_eq h, tdR_succ (pairFreeCx X) (pairFreeCx X) k a b' h u v,
    pairFreeCx_d_eq, tensorD_eq_dTgt X b' v]
  exact (padFour_of_eq hab u (dTgt X (ZMod 2) b' v)).symm

/-! ## The forms the computation consumes -/

theorem padFourL_succ_eq' (X : TopCat.{0}) (k a' b : ℕ)
    (u : PairIdx X (a' + 1) →₀ ZMod 2) (v : PairIdx X b →₀ ZMod 2) :
    padFourL X k (a' + 1) b u v = padFour X k a' b (dTgt X (ZMod 2) a' u) v := by
  by_cases h : a' + 1 + b = k + 1
  · exact padFourL_succ_eq X k a' b h u v
  · rw [padFourL_of_ne h, padFour_of_ne (show ¬ a' + b = k by omega)]

theorem padFourR_succ_eq' (X : TopCat.{0}) (k a b' : ℕ)
    (u : PairIdx X a →₀ ZMod 2) (v : PairIdx X (b' + 1) →₀ ZMod 2) :
    padFourR X k a (b' + 1) u v = padFour X k a b' u (dTgt X (ZMod 2) b' v) := by
  by_cases h : a + (b' + 1) = k + 1
  · exact padFourR_succ_eq X k a b' h u v
  · rw [padFourR_of_ne h, padFour_of_ne (show ¬ a + b' = k by omega)]

end

end Steenrod
end CharClass
end K1Injectivity
