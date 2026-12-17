/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CartanMidFourChainMap
public import K1Injectivity.CharClass.SteenrodFourfoldBRight

/-! # Transporting the computation through the interchange -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open K1Injectivity.Singular

namespace K1Injectivity
namespace CharClass
namespace Steenrod

noncomputable section

/-- `B` on a basis element, **before** the middle interchange. -/
noncomputable def compBPreGen (X : TopCat.{0}) (k i : ℕ) {N : ℕ}
    (σ : singularSimplices X N) : TensorIdx (pairFreeCx X) (pairFreeCx X) k →₀ ZMod 2 :=
  ∑ p ∈ Finset.range (i + 1),
    Finsupp.linearCombination (ZMod 2) (compBPre X k i p N) (phiZero X N σ)

/-- **`B` is the interchange of the pre-interchange value.**  The interchange is
linear, so it passes through both the sum over the resolution index and the
linear combination over the basis of `Φ₀(σ)`. -/
theorem compBGen_eq_midSwap (X : TopCat.{0}) (k i : ℕ) {N : ℕ}
    (σ : singularSimplices X N) :
    compBGen X k i σ
      = midSwap (singFreeCx X) (singFreeCx X) (singFreeCx X) (singFreeCx X) k
          (compBPreGen X k i σ) := by
  unfold compBGen compBPreGen
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact (apply_linearCombination'
    (midSwap (singFreeCx X) (singFreeCx X) (singFreeCx X) (singFreeCx X) k)
    (compBPre X k i p N) (phiZero X N σ)).symm

/-- **The differential of `B` is the interchange of the differential of the
pre-interchange value.**  So the whole computation may be done before the
interchange and carried across at the end. -/
theorem tensorD_compBGen_eq (X : TopCat.{0}) (k i : ℕ) {N : ℕ}
    (σ : singularSimplices X N) :
    tensorD (pairFreeCx X) (pairFreeCx X) k (compBGen X (k + 1) i σ)
      = midSwap (singFreeCx X) (singFreeCx X) (singFreeCx X) (singFreeCx X) k
          (tensorD (pairFreeCx X) (pairFreeCx X) k (compBPreGen X (k + 1) i σ)) := by
  rw [compBGen_eq_midSwap, tensorD_midSwap]

/-- The action that swaps inside each block, on the fourfold. -/
noncomputable def innerSwapFour (X : TopCat.{0}) (k : ℕ) :
    (TensorIdx (pairFreeCx X) (pairFreeCx X) k →₀ ZMod 2) →ₗ[ZMod 2]
      (TensorIdx (pairFreeCx X) (pairFreeCx X) k →₀ ZMod 2) :=
  tenHom (swapHom (singFreeCx X)) (swapHom (singFreeCx X)) k

/-- **The conjugation.**  The interchange carries swapping inside each block to
exchanging the blocks.  This is why the second composite intertwines the
generator with `(13)(24)`, and it is the one line the first version of `compB`
was missing. -/
theorem midSwap_innerSwap (X : TopCat.{0}) (k : ℕ)
    (y : TensorIdx (pairFreeCx X) (pairFreeCx X) k →₀ ZMod 2) :
    midSwap (singFreeCx X) (singFreeCx X) (singFreeCx X) (singFreeCx X) k
        (innerSwapFour X k y)
      = tenSwap (pairFreeCx X) k
          (midSwap (singFreeCx X) (singFreeCx X) (singFreeCx X) (singFreeCx X) k y) :=
  midSwap_blockSwap (singFreeCx X) k y

end

end Steenrod
end CharClass
end K1Injectivity
