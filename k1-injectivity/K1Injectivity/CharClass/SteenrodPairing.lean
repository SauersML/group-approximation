/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.SteenrodPairBoundary

/-! # Pairing the diagonal against two cochains -/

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

/-- **Pairing a bidegree of the tensor square against two cochains**: on a basis
pair, the product of the two values, extended linearly. -/
noncomputable def pairEval (a b : ℕ)
    (α : singularCochainGroup (ZMod 2) X a) (β : singularCochainGroup (ZMod 2) X b) :
    tensorTwo X a b →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.linearCombination (ZMod 2)
    (fun p : singularSimplices X a × singularSimplices X b =>
      cochainEval a α p.1 * cochainEval b β p.2)

theorem pairEval_single (a b : ℕ)
    (α : singularCochainGroup (ZMod 2) X a) (β : singularCochainGroup (ZMod 2) X b)
    (p : singularSimplices X a × singularSimplices X b) (c : ZMod 2) :
    pairEval a b α β (Finsupp.single p c)
      = c * (cochainEval a α p.1 * cochainEval b β p.2) := by
  unfold pairEval
  simp

/-- On a single cut, the pairing is the product of the two face values.  Both
sides vanish when either family has the wrong size, and for the same reason. -/
theorem pairEval_facePair (a b : ℕ) {n : ℕ}
    (α : singularCochainGroup (ZMod 2) X a) (β : singularCochainGroup (ZMod 2) X b)
    (σ : singularSimplices X n) (A B : Finset (Fin (n + 1))) :
    pairEval a b α β (facePair a b σ A B) = faceVal a α σ A * faceVal b β σ B := by
  by_cases hA : A.card = a + 1
  · by_cases hB : B.card = b + 1
    · rw [facePair_of_card a b σ hA hB, pairEval_single, faceVal_of_card a α σ hA,
        faceVal_of_card b β σ hB, one_mul]
    · rw [facePair_eq_zero_right a b σ hB, map_zero, faceVal_of_card_ne β σ hB,
        mul_zero]
  · rw [facePair_eq_zero_left a b σ hA, map_zero, faceVal_of_card_ne α σ hA,
      zero_mul]

/-- **The bridge.**  Pairing two cochains against the cut diagonal is evaluating
their cup-`i` product.  Both sides are literally the same sum over the same cut
sets. -/
theorem pairEval_steenrodDiag (i a b n : ℕ)
    (α : singularCochainGroup (ZMod 2) X a) (β : singularCochainGroup (ZMod 2) X b)
    (σ : singularSimplices X n) :
    pairEval a b α β (steenrodDiag i a b σ)
      = cochainEval n (cochainCupI i a b n α β) σ := by
  unfold steenrodDiag
  rw [map_sum, cochainCupI_eval]
  exact Finset.sum_congr rfl fun S _ =>
    pairEval_facePair a b α β σ (cutU S) (cutV S)

end

end Steenrod
end CharClass
end K1Injectivity
