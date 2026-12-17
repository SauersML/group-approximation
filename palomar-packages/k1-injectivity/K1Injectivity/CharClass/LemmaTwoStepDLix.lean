/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LemmaTwoStepCAbsEquiv
public import K1Injectivity.CharClass.ParityEvenTransport
public import K1Injectivity.CharClass.ThomStepCEuler

/-! # Step D at the geometric model, and both steps about one class -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace K1Injectivity.CharClass

open scoped Matrix
open CategoryTheory
open K1Injectivity.STW59
open K1Injectivity.Singular

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {dd : Fin ℓ → ℕ}

/-! ## 1. Step D's data, at `lixN` -/

/-- **The data of the even side of Lemma 2** at the mapping-torus base `lixN dd`, for a
family `γ` of classes. -/
structure WuStepDLix (dd : Fin ℓ → ℕ) (γ : ℕ → TotalH (lixN dd)) where
  /-- The Künneth coordinates of the classes. -/
  S : KnTwo.ChernSplit (baseY dd) (fun k => TotalH.map (Wu.lixIso dd).inv (γ k))
  /-- The splitting principle, with the flag space hidden. -/
  hsplit : Wu.HasSplitting (lixN dd) γ
  /-- The generators of the projective factors. -/
  gen : Fin ℓ → TotalH (KnTwo.YTop (baseY dd))
  /-- The slice identification. -/
  hslice : ∀ q : ℕ,
    Wu.splitA dd S q = (sliceClass (Finset.univ : Finset (Fin ℓ)) gen dd).coeff q

theorem WuStepDLix.gamma_top_eq_zero (hC : Wu.CartanTotal) (hd : ∀ j, Even (dd j))
    {γ : ℕ → TotalH (lixN dd)} (D : WuStepDLix dd γ) :
    γ (lixRank dd) = 0 :=
  Wu.lix_gamma_top_eq_zero dd hC γ D.S D.hsplit D.gen hd D.hslice

/-! ## 2. Step D at the real objects -/

/-- **Step D**, over the mapping tori, at `lixN`. -/
theorem stepD_of_wuLix (chern : LixChernDeg dd) (hC : Wu.CartanTotal)
    (hd : ∀ j, Even (dd j))
    (data : ∀ (G : baseM dd → Matrix (VIdx dd) (VIdx dd) ℂ), Continuous G →
      (∀ m, IsCornerUnitary (Vmat m) (G m)) →
      WuStepDLix dd (lixChernOf chern (mappingTorus Vmat G circHoriz circHeight))) :
    ∀ G : baseM dd → Matrix (VIdx dd) (VIdx dd) ℂ, Continuous G →
      (∀ m, IsCornerUnitary (Vmat m) (G m)) →
      lixTopClass chern (mappingTorus Vmat G circHoriz circHeight) = 0 :=
  fun G hGc hGu => (data G hGc hGu).gamma_top_eq_zero hC hd

end K1Injectivity.CharClass
