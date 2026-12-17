/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.SteenrodCochain

/-! # The cup-`i` product vanishes when a factor outranks the simplex -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Limits AlgebraicTopology Simplicial SimplexCategory
open K1Injectivity.Singular
open K1Injectivity.Singular.AlexanderWhitney

namespace K1Injectivity.CharClass

noncomputable section

variable {X : TopCat.{0}}

theorem cochainCupI_eq_zero_of_lt_left (i a b n : ℕ) (h : n < a)
    (γ : singularCochainGroup (ZMod 2) X a) (δ : singularCochainGroup (ZMod 2) X b) :
    cochainCupI i a b n γ δ = 0 := by
  apply cochain_ext
  intro σ
  rw [cochainCupI_eval, cochainEval_zero]
  refine Finset.sum_eq_zero fun S _ => ?_
  refine mul_eq_zero_of_left (faceVal_of_card_ne γ σ ?_) _
  have hcard : (cutU S).card ≤ n + 1 := by
    have hle := Finset.card_le_univ (cutU S)
    simpa using hle
  omega

/-- **Cochain-level instability.**  The cup-`i` square of an `a`-cochain, at the
degree it lands in, vanishes once `i` exceeds `a`.  For a positive degree the
simplex is too small for either factor; in degree zero the bidegree fails
instead. -/
theorem cochainCupI_self_eq_zero_of_lt (a i : ℕ) (h : a < i)
    (γ : singularCochainGroup (ZMod 2) X a) :
    cochainCupI i a a (a + a - i) γ γ = 0 := by
  by_cases ha : a = 0
  · subst ha
    exact cochainCupI_of_degree_ne i 0 0 (0 + 0 - i) (by omega) γ γ
  · exact cochainCupI_eq_zero_of_lt_left i a a (a + a - i) (by omega) γ γ

end

end K1Injectivity.CharClass
