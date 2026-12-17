/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CartanSourceBoundary
public import K1Injectivity.CharClass.CartanTargetEquivariance
public import K1Injectivity.CharClass.SteenrodDiagonalPhi

/-! # `X ↦ S(X) ⊗ S(X)` is functorial, equivariantly and over the pair differential -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

namespace K1Injectivity.CharClass

open CategoryTheory
open K1Injectivity.Singular
open K1Injectivity.Singular.AlexanderWhitney

noncomputable section

/-! ## 1. Pushforward of simplices, functorially -/

theorem pushSimplex_id (X : TopCat.{0}) (n : ℕ) (σ : singularSimplices X n) :
    pushSimplex (𝟙 X) n σ = σ := by
  apply (simplexEquiv X n).injective
  rw [simplexEquiv_pushSimplex, Category.comp_id]

theorem pushSimplex_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ)
    (σ : singularSimplices X n) :
    pushSimplex (f ≫ g) n σ = pushSimplex g n (pushSimplex f n σ) := by
  apply (simplexEquiv Z n).injective
  rw [simplexEquiv_pushSimplex, simplexEquiv_pushSimplex, simplexEquiv_pushSimplex,
    Category.assoc]

end

end K1Injectivity.CharClass
