/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.SliceVLineRoots

/-! # The generator of a projective factor, stated once -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass
namespace LH

open CategoryTheory
open K1Injectivity.STW59
open K1Injectivity.CharClass.Bundle

noncomputable section

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {dd : Fin ℓ → ℕ}

/-- **The generator of the `j`-th projective factor**, as an element of the total
cohomology ring of the base: the degree-two generator of `ℂP^{dd j}` pulled back
along the projection to that factor. -/
def sliceGen (dd : Fin ℓ → ℕ) (hdd : ∀ j, 0 < dd j) (j : Fin ℓ) :
    TotalH (KnTwo.YTop (baseY dd)) :=
  TotalH.of (KnTwo.YTop (baseY dd)) 2
    (pull (cmap (evalFactor dd j)) 2 (cpGen (dd j) (hdd j)))

/-- **Every block line over the factor `j` has that generator as its class.**  The
block index only records *which* copy, so the `dd j` blocks over one factor all
contribute the same generator, and the slice polynomial sees it with multiplicity
`dd j`. -/
theorem sliceGen_eq_root (dd : Fin ℓ → ℕ) (hdd : ∀ j, 0 < dd j) (β : HBlk dd) :
    TotalH.of (KnTwo.YTop (baseY dd)) 2
        (lineEulerOf (vLineYBundle (Sum.inr β)) (trace_vLineY (Sum.inr β)))
      = sliceGen dd hdd β.1 :=
  congrArg (TotalH.of (KnTwo.YTop (baseY dd)) 2)
    (lineEulerOf_vLineYBundle_inr β (hdd β.1))

end

end LH
end CharClass
end K1Injectivity
