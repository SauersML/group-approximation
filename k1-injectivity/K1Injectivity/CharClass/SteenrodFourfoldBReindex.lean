/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.SteenrodFourfoldBEdge

/-! # The reindexing, instantiated -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open K1Injectivity.Singular

namespace K1Injectivity
namespace CharClass
namespace Steenrod

noncomputable section

variable {X : TopCat.{0}}

/-- The surviving left family: the low part of the left block, which is absent at
splitting `0`. -/
noncomputable def cancelA (X : TopCat.{0}) (k i c d : ℕ)
    (ρ : singularSimplices X c) (τ : singularSimplices X d) :
    ℕ → (TensorIdx (pairFreeCx X) (pairFreeCx X) k →₀ ZMod 2)
  | 0 => 0
  | p + 1 =>
      padFour X k (c + p) (d + (i - p)) (phiAtDeg X (c + p) p ρ)
        ((groupRingGen ^ (p + 1)) • phiAtDeg X (d + (i - p)) (i - p) τ)

/-- The surviving right family: the half of the low part of the right block that
carries the higher power of the generator. -/
noncomputable def cancelB (X : TopCat.{0}) (k i c d : ℕ)
    (ρ : singularSimplices X c) (τ : singularSimplices X d) (p : ℕ) :
    TensorIdx (pairFreeCx X) (pairFreeCx X) k →₀ ZMod 2 :=
  padFour X k (c + p) (d + (i - p)) (phiAtDeg X (c + p) p ρ)
    ((groupRingGen ^ (p + 1)) • phiAtDeg X (d + (i - p)) (i - p) τ)

/-- **The shift identity**, and it is definitional: the left family read one step
later is the right family, not merely equal to it. -/
theorem cancelA_succ (X : TopCat.{0}) (k i c d : ℕ)
    (ρ : singularSimplices X c) (τ : singularSimplices X d) (p : ℕ) :
    cancelA X k i c d ρ τ (p + 1) = cancelB X k i c d ρ τ p := rfl

theorem cancelA_zero (X : TopCat.{0}) (k i c d : ℕ)
    (ρ : singularSimplices X c) (τ : singularSimplices X d) :
    cancelA X k i c d ρ τ 0 = 0 := rfl

/-- **The cancellation.**  The two surviving families sum to zero. -/
theorem sum_cancelA_cancelB (X : TopCat.{0}) (k i c d n : ℕ)
    (ρ : singularSimplices X c) (τ : singularSimplices X d) :
    (∑ p ∈ Finset.range (n + 1), cancelA X k i c d ρ τ p)
        + ∑ p ∈ Finset.range n, cancelB X k i c d ρ τ p = 0 :=
  sum_shift_cancel n (cancelA X k i c d ρ τ) (cancelB X k i c d ρ τ)
    (cancelA_succ X k i c d ρ τ) (cancelA_zero X k i c d ρ τ)

end

end Steenrod
end CharClass
end K1Injectivity
