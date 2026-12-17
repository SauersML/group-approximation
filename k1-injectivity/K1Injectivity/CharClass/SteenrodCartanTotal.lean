/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.SteenrodTotal

/-! # The Cartan formula, transported to the total ring -/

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

/-- **The graded Cartan formula, cast-free.** -/
def CartanOf (X : TopCat.{0}) : Prop :=
  ∀ (n p q : ℕ) (a : Hmod2 X p) (b : Hmod2 X q),
    TotalH.of X (n + (p + q)) (Sq n (cup a b))
      = ∑ i ∈ Finset.range (n + 1),
          TotalH.of X (i + p) (Sq i a) * TotalH.of X ((n - i) + q) (Sq (n - i) b)

/-- Both sides are
biadditive, so the graded formula on a pair of homogeneous classes propagates
over the direct sum. -/
theorem SqH_mul_of_cartanOf (hcart : CartanOf X) (n : ℕ) (u v : TotalH X) :
    SqH X n (u * v) = ∑ i ∈ Finset.range (n + 1), SqH X i u * SqH X (n - i) v := by
  induction u using DirectSum.induction_on with
  | zero => simp
  | of p a =>
      induction v using DirectSum.induction_on with
      | zero => simp
      | of q b =>
          show SqH X n (TotalH.of X p a * TotalH.of X q b)
            = ∑ i ∈ Finset.range (n + 1),
                SqH X i (TotalH.of X p a) * SqH X (n - i) (TotalH.of X q b)
          rw [← TotalH.of_mul, SqH_of]
          simp only [SqH_of]
          exact hcart n p q a b
      | add v₁ v₂ hv₁ hv₂ =>
          simp only [mul_add, map_add, hv₁, hv₂, Finset.sum_add_distrib]
  | add u₁ u₂ hu₁ hu₂ =>
      simp only [add_mul, map_add, hu₁, hu₂, Finset.sum_add_distrib]

end

end Steenrod
end CharClass
end K1Injectivity
