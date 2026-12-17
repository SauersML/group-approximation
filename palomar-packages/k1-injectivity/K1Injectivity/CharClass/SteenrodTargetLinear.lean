/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.SteenrodPairCell

/-! # The target differential is equivariant, and group-ring linear -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Limits AlgebraicTopology Simplicial SimplexCategory
open K1Injectivity.Singular
open K1Injectivity.Singular.AlexanderWhitney

namespace K1Injectivity
namespace CharClass
namespace Steenrod

noncomputable section

variable {X : TopCat.{0}}

/-! ## 1. The swap exchanges the two halves -/

theorem swapEnd_dLeft (X : TopCat.{0}) (k a b : ℕ) (h : a + b = k + 1) (h' : b + a = k + 1)
    (σ : singularSimplices X a) (τ : singularSimplices X b) :
    swapEnd X k (dLeft X (ZMod 2) k a b h σ τ) = dRight X (ZMod 2) k b a h' τ σ := by
  cases a with
  | zero =>
      rw [dLeft_zero, dRight_zero]
      exact map_zero (swapEnd X k)
  | succ a' =>
      rw [dLeft_succ, dRight_succ, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact swapEnd_single X k _ 1

theorem swapEnd_dRight (X : TopCat.{0}) (k a b : ℕ) (h : a + b = k + 1) (h' : b + a = k + 1)
    (σ : singularSimplices X a) (τ : singularSimplices X b) :
    swapEnd X k (dRight X (ZMod 2) k a b h σ τ) = dLeft X (ZMod 2) k b a h' τ σ := by
  cases b with
  | zero =>
      rw [dRight_zero, dLeft_zero]
      exact map_zero (swapEnd X k)
  | succ b' =>
      rw [dRight_succ, dLeft_succ, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact swapEnd_single X k _ 1

theorem swapEnd_dGen (X : TopCat.{0}) (k : ℕ) (q : PairIdx X (k + 1)) :
    swapEnd X k (dGen X (ZMod 2) k q) = dGen X (ZMod 2) k (swapIdx q) := by
  have hq : q.1.val.1 + q.1.val.2 = k + 1 := q.1.property
  have hswap : dGen X (ZMod 2) k (swapIdx q)
      = dLeft X (ZMod 2) k q.1.val.2 q.1.val.1 (by omega) q.2.2 q.2.1
        + dRight X (ZMod 2) k q.1.val.2 q.1.val.1 (by omega) q.2.2 q.2.1 := rfl
  rw [dGen_eq, hswap, map_add,
    swapEnd_dLeft X k q.1.val.1 q.1.val.2 q.1.property (by omega) q.2.1 q.2.2,
    swapEnd_dRight X k q.1.val.1 q.1.val.2 q.1.property (by omega) q.2.1 q.2.2]
  exact add_comm _ _

/-- **The target differential is equivariant.** -/
theorem swapEnd_dTgt (X : TopCat.{0}) (k : ℕ) (y : PairIdx X (k + 1) →₀ ZMod 2) :
    swapEnd X k (dTgt X (ZMod 2) k y) = dTgt X (ZMod 2) k (swapEnd X (k + 1) y) := by
  classical
  refine Finsupp.induction_linear y ?_ ?_ ?_
  · simp
  · intro u v hu hv
    rw [map_add, map_add, hu, hv, map_add, map_add]
  · intro q c
    rw [dTgt_single, map_smul, swapEnd_single, dTgt_single]
    exact congrArg (fun z => c • z) (swapEnd_dGen X k q)

/-! ## 2. Linearity over the group ring -/

/-- **The target differential is `Λ`-linear**, for the module structure in which
the generator acts by the geometric swap. -/
theorem dTgt_smul (X : TopCat.{0}) (k : ℕ) (c : GroupRingZ2)
    (y : PairIdx X (k + 1) →₀ ZMod 2) :
    dTgt X (ZMod 2) k (c • y) = c • dTgt X (ZMod 2) k y := by
  refine MonoidAlgebra.induction_on
    (motive := fun c : GroupRingZ2 =>
      dTgt X (ZMod 2) k (c • y) = c • dTgt X (ZMod 2) k y) c ?_ ?_ ?_
  · intro m
    rcases zmod2_eq_zero_or_one (Multiplicative.toAdd m) with hm | hm
    · have hm1 : m = 1 := by
        show Multiplicative.ofAdd (Multiplicative.toAdd m) = Multiplicative.ofAdd (0 : ZMod 2)
        rw [hm]
      have hone : (MonoidAlgebra.of (ZMod 2) (Multiplicative (ZMod 2)) m : GroupRingZ2) = 1 := by
        rw [hm1, map_one]
      rw [hone, one_smul, one_smul]
    · have hm1 : m = Multiplicative.ofAdd (1 : ZMod 2) := by
        show Multiplicative.ofAdd (Multiplicative.toAdd m) = Multiplicative.ofAdd (1 : ZMod 2)
        rw [hm]
      have hgen : (MonoidAlgebra.of (ZMod 2) (Multiplicative (ZMod 2)) m : GroupRingZ2)
          = groupRingGen := by
        rw [hm1]
        rfl
      rw [hgen, groupRingGen_smul, groupRingGen_smul]
      exact (swapEnd_dTgt X k y).symm
  · intro c₁ c₂ h₁ h₂
    rw [add_smul, map_add, h₁, h₂, add_smul]
  · intro r c hc
    rcases zmod2_eq_zero_or_one r with hr | hr
    · rw [hr, zero_smul]
      simp
    · rw [hr, one_smul]
      exact hc

end

end Steenrod
end CharClass
end K1Injectivity
