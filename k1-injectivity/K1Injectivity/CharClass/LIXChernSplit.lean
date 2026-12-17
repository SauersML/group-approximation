/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LIXChernSliceNatural

/-! # The `ChernSplit` of the Chern classes on a mapping torus -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass

open CategoryTheory
open K1Injectivity.STW59

noncomputable section

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {dd : Fin ℓ → ℕ}

/-- **`WuStepDLix`'s `S` field**, for the mod-2 Chern classes of a mapping torus.

Nothing is assumed beyond continuity and the corner-unitary condition, because the
splitting is not a property of the classes: it follows from their sitting in even
degrees, which `lixChern`'s type records and `lixChernOf_mappingTorus` transfers to
the ring-valued family.

This is the choice of `S` that `hslice_of_props` is stated against.  Any other
splitting leaves `hslice` reopened, so an assembly should cite this one. -/
def lixChernSplit (dd : Fin ℓ → ℕ)
    (G : baseM dd → Matrix (VIdx dd) (VIdx dd) ℂ) (hGc : Continuous G)
    (hGu : ∀ m, IsCornerUnitary (Vmat m) (G m)) :
    KnTwo.ChernSplit (baseY dd)
      (fun k => TotalH.map (Wu.lixIso dd).inv
        (lixChernOf (lixChern dd)
          (mappingTorus Vmat G circHoriz circHeight) k)) :=
  Wu.chernSplitOfGraded dd
    (lixChernOf (lixChern dd) (mappingTorus Vmat G circHoriz circHeight))
    (lixChern dd (mappingTorus Vmat G circHoriz circHeight)
      (continuous_mappingTorus_lix hGc) (isStarProjection_mappingTorus_lix hGu))
    (fun k => lixChernOf_mappingTorus (lixChern dd) hGc hGu k)

end

end CharClass
end K1Injectivity
