/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LemmaTwoGlue
public import K1Injectivity.CharClass.LemmaTwoStepDLix
public import K1Injectivity.CharClass.SliceValueV

/-! # Lemma 2 from the raw odd-side nonvanishing, with Step D discharged -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace K1Injectivity.CharClass

open scoped Matrix
open K1Injectivity.STW59

set_option linter.unusedSectionVars false

/-- **Step D, unconditionally, at every stage.** -/
theorem lixStepD_unconditional (j : ℕ)
    (G : baseM (LIX.lixDD j) → Matrix (VIdx (LIX.lixDD j)) (VIdx (LIX.lixDD j)) ℂ)
    (hGc : Continuous G) (hGu : ∀ m, IsCornerUnitary (Vmat m) (G m)) :
    lixTopClass (lixChern (LIX.lixDD j)) (mappingTorus Vmat G circHoriz circHeight) = 0 :=
  stepD_of_wuLix (lixChern (LIX.lixDD j)) Wu.cartanTotal (LIX.even_lixDD j)
    (data_of_vSliceValue
      (fun j' => ⟨LH.sliceGen (LIX.lixDD j') (LIX.lixDD_pos j'),
        vSliceValue_sliceGen (LIX.lixDD j') (LIX.lixDD_pos j')⟩) j)
    G hGc hGu

/-- **`LIX.LemmaTwoHolds`, from the raw odd-side nonvanishing alone.** -/
theorem lemmaTwoHolds_of_oddNonvanishing
    (h : ∀ j : ℕ,
      ∀ G : baseM (LIX.lixDD j) → Matrix (VIdx (LIX.lixDD j)) (VIdx (LIX.lixDD j)) ℂ,
        Continuous G → (∀ m, IsCornerUnitary (Vmat m) (G m)) →
        (∀ m, G m *ᵥ Sum.elim (aVec m) 0 = Sum.elim (bVec m) 0) →
        lixTopClass (lixChern (LIX.lixDD j)) (mappingTorus Vmat G circHoriz circHeight)
          ≠ 0) :
    LIX.LemmaTwoHolds :=
  lemmaTwoHolds_of fun j =>
    ⟨TotalH (lixN (LIX.lixDD j)), inferInstance, lixTopClass (lixChern (LIX.lixDD j)),
      h j, fun G hGc hGu => lixStepD_unconditional j G hGc hGu⟩

end K1Injectivity.CharClass
