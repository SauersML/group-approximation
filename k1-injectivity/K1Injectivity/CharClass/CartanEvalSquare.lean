/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CartanEvalComposeA
public import K1Injectivity.CharClass.SteenrodSquare

/-! # Composite A evaluates to the square of the cup product -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open K1Injectivity.Singular

namespace K1Injectivity.CharClass

noncomputable section

variable {X : TopCat.{0}} (p q : ℕ)
  (α : singularCochainGroup (ZMod 2) X p) (β : singularCochainGroup (ZMod 2) X q)

/-- **The left-hand side of the Cartan formula.**  Composite A, evaluated on the
`W`-index `j` of a simplex of degree `j + m`, is the cochain representing
`Sqʲ` of the cup product. -/
theorem fourEvalF2_compA_sqCochain (j : ℕ) (hj : j ≤ p + q)
    (σ : singularSimplices X (j + (p + q))) :
    fourEvalF2 X p q α β (p + q + (p + q))
        (tenHom (awHom X) (awHom X) (p + q + (p + q))
          (Steenrod.phiPair X (p + q + (p + q)) ⟨⟨j + (p + q), by omega⟩, σ⟩))
      = cochainEval (j + (p + q)) (sqCochain (p + q) j (cochainCup p q α β)) σ := by
  rw [fourEvalF2_compA_phiPair p q α β (p + q + (p + q)) rfl]
  show cochainEval (j + (p + q))
      (cochainCupI (p + q + (p + q) - (j + (p + q))) (p + q) (p + q) (j + (p + q))
        (cochainCup p q α β) (cochainCup p q α β)) σ = _
  rw [show p + q + (p + q) - (j + (p + q)) = p + q - j from by omega]
  rfl

end

end K1Injectivity.CharClass
