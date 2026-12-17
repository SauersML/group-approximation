/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LIXChernSplit
public import K1Injectivity.CharClass.LemmaTwoStepDLix
public import K1Injectivity.CharClass.ParityEvenLixSplitting

/-! # Step D's data with the splitting pinned -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace K1Injectivity.CharClass

open scoped Matrix
open K1Injectivity.STW59

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {dd : Fin ℓ → ℕ}

/-- **Step D's data, with the splitting pinned**: the field `S` of `WuStepDLix` is
`lixChernSplit`. -/
structure WuStepDPinned (dd : Fin ℓ → ℕ)
    (G : baseM dd → Matrix (VIdx dd) (VIdx dd) ℂ) (hGc : Continuous G)
    (hGu : ∀ m, IsCornerUnitary (Vmat m) (G m)) where
  /-- The splitting principle, with the flag space hidden. -/
  hsplit : Wu.HasSplitting (lixN dd)
    (lixChernOf (lixChern dd) (mappingTorus Vmat G circHoriz circHeight))
  /-- The generators of the projective factors. -/
  gen : Fin ℓ → TotalH (KnTwo.YTop (baseY dd))
  /-- The slice identification, against the pinned splitting. -/
  hslice : ∀ q : ℕ,
    Wu.splitA dd (lixChernSplit dd G hGc hGu) q
      = (sliceClass (Finset.univ : Finset (Fin ℓ)) gen dd).coeff q

/-- The data with the splitting pinned gives the data of `WuStepDLix`. -/
def WuStepDPinned.toWuStepDLix
    {G : baseM dd → Matrix (VIdx dd) (VIdx dd) ℂ} {hGc : Continuous G}
    {hGu : ∀ m, IsCornerUnitary (Vmat m) (G m)} (D : WuStepDPinned dd G hGc hGu) :
    WuStepDLix dd (lixChernOf (lixChern dd)
      (mappingTorus Vmat G circHoriz circHeight)) where
  S := lixChernSplit dd G hGc hGu
  hsplit := D.hsplit
  gen := D.gen
  hslice := D.hslice

/-! ## The splitting principle -/

/-- **Step D's data on the slice alone**: the splitting and the splitting principle are supplied. -/
structure WuStepDSlice (dd : Fin ℓ → ℕ)
    (G : baseM dd → Matrix (VIdx dd) (VIdx dd) ℂ) (hGc : Continuous G)
    (hGu : ∀ m, IsCornerUnitary (Vmat m) (G m)) where
  /-- The generators of the projective factors. -/
  gen : Fin ℓ → TotalH (KnTwo.YTop (baseY dd))
  /-- The slice identification, against the pinned splitting. -/
  hslice : ∀ q : ℕ,
    Wu.splitA dd (lixChernSplit dd G hGc hGu) q
      = (sliceClass (Finset.univ : Finset (Fin ℓ)) gen dd).coeff q

def WuStepDSlice.toWuStepDPinned
    {G : baseM dd → Matrix (VIdx dd) (VIdx dd) ℂ} {hGc : Continuous G}
    {hGu : ∀ m, IsCornerUnitary (Vmat m) (G m)} (D : WuStepDSlice dd G hGc hGu) :
    WuStepDPinned dd G hGc hGu where
  hsplit := Wu.hasSplitting_lix G hGc hGu
  gen := D.gen
  hslice := D.hslice

end K1Injectivity.CharClass
