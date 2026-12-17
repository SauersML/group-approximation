/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.SteenrodFourfoldB

/-! # The two engines of the chain-map computation for `B` -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open K1Injectivity.Singular
open K1Injectivity.Singular.AlexanderWhitney

namespace K1Injectivity
namespace CharClass
namespace Steenrod

noncomputable section

/-! ## 1. The boundary identity at a free index -/

/-- **The boundary identity for `Φ` at index `i + 1`.**  The `(1 + T)` term is
present exactly because the index is a successor. -/
theorem dTgt_phiAtDeg_succ (X : TopCat.{0}) (k i M : ℕ)
    (σ : singularSimplices X (M + 1)) :
    dTgt X (ZMod 2) k (phiAtDeg X (k + 1) (i + 1) σ)
      = (phiAtDeg X k i σ + swapEnd X k (phiAtDeg X k i σ))
        + ∑ jj : Fin (M + 2), phiAtDeg X k (i + 1) (faceSimplex X M jj σ) := by
  unfold phiAtDeg
  rw [dTgt_phiSum k (i + 1) σ]
  exact chainmap_case_mid k i M (i + 1) (i + 1) rfl rfl σ

/-- **The boundary identity at index `0`.**  At the Alexander–Whitney end there
is no `(1 + T)` term. -/
theorem dTgt_phiAtDeg_zero (X : TopCat.{0}) (k M : ℕ)
    (σ : singularSimplices X (M + 1)) :
    dTgt X (ZMod 2) k (phiAtDeg X (k + 1) 0 σ)
      = ∑ jj : Fin (M + 2), phiAtDeg X k 0 (faceSimplex X M jj σ) := by
  unfold phiAtDeg
  rw [dTgt_phiSum k 0 σ]
  exact chainmap_case_last k M 0 0 rfl rfl σ

/-! ## 2. The Leibniz rule, totalised -/

/-- The boundary in the first block of a decomposable, and `0` off the diagonal
of degrees. -/
noncomputable def padFourL (X : TopCat.{0}) (k a b : ℕ)
    (u : PairIdx X a →₀ ZMod 2) (v : PairIdx X b →₀ ZMod 2) :
    TensorIdx (pairFreeCx X) (pairFreeCx X) k →₀ ZMod 2 :=
  if h : a + b = k + 1 then tdL (pairFreeCx X) (pairFreeCx X) k a b h u v else 0

/-- The boundary in the second block. -/
noncomputable def padFourR (X : TopCat.{0}) (k a b : ℕ)
    (u : PairIdx X a →₀ ZMod 2) (v : PairIdx X b →₀ ZMod 2) :
    TensorIdx (pairFreeCx X) (pairFreeCx X) k →₀ ZMod 2 :=
  if h : a + b = k + 1 then tdR (pairFreeCx X) (pairFreeCx X) k a b h u v else 0

theorem padFourL_of_eq {X : TopCat.{0}} {k a b : ℕ} (h : a + b = k + 1)
    (u : PairIdx X a →₀ ZMod 2) (v : PairIdx X b →₀ ZMod 2) :
    padFourL X k a b u v = tdL (pairFreeCx X) (pairFreeCx X) k a b h u v :=
  dite_eq_left h

theorem padFourL_of_ne {X : TopCat.{0}} {k a b : ℕ} (h : ¬ a + b = k + 1)
    (u : PairIdx X a →₀ ZMod 2) (v : PairIdx X b →₀ ZMod 2) :
    padFourL X k a b u v = 0 :=
  dite_eq_right h

theorem padFourR_of_eq {X : TopCat.{0}} {k a b : ℕ} (h : a + b = k + 1)
    (u : PairIdx X a →₀ ZMod 2) (v : PairIdx X b →₀ ZMod 2) :
    padFourR X k a b u v = tdR (pairFreeCx X) (pairFreeCx X) k a b h u v :=
  dite_eq_left h

theorem padFourR_of_ne {X : TopCat.{0}} {k a b : ℕ} (h : ¬ a + b = k + 1)
    (u : PairIdx X a →₀ ZMod 2) (v : PairIdx X b →₀ ZMod 2) :
    padFourR X k a b u v = 0 :=
  dite_eq_right h

/-- **The Leibniz rule for the fourfold**, on a totalised decomposable, with no
degree side condition on either side. -/
theorem tensorD_padFour (X : TopCat.{0}) (k a b : ℕ)
    (u : PairIdx X a →₀ ZMod 2) (v : PairIdx X b →₀ ZMod 2) :
    tensorD (pairFreeCx X) (pairFreeCx X) k (padFour X (k + 1) a b u v)
      = padFourL X k a b u v + padFourR X k a b u v := by
  by_cases h : a + b = k + 1
  · rw [padFour_of_eq h, padFourL_of_eq h, padFourR_of_eq h]
    exact tensorD_tenElt (pairFreeCx X) (pairFreeCx X) k a b h u v
  · rw [padFour_of_ne h, padFourL_of_ne h, padFourR_of_ne h, add_zero]
    exact map_zero (tensorD (pairFreeCx X) (pairFreeCx X) k)

theorem padFourL_zero_deg (X : TopCat.{0}) (k b : ℕ)
    (u : PairIdx X 0 →₀ ZMod 2) (v : PairIdx X b →₀ ZMod 2) :
    padFourL X k 0 b u v = 0 := by
  by_cases h : 0 + b = k + 1
  · rw [padFourL_of_eq h]
    exact tdL_zero (pairFreeCx X) (pairFreeCx X) k b h u v
  · exact padFourL_of_ne h u v

theorem padFourR_zero_deg (X : TopCat.{0}) (k a : ℕ)
    (u : PairIdx X a →₀ ZMod 2) (v : PairIdx X 0 →₀ ZMod 2) :
    padFourR X k a 0 u v = 0 := by
  by_cases h : a + 0 = k + 1
  · rw [padFourR_of_eq h]
    exact tdR_zero (pairFreeCx X) (pairFreeCx X) k a h u v
  · exact padFourR_of_ne h u v

end

end Steenrod
end CharClass
end K1Injectivity
