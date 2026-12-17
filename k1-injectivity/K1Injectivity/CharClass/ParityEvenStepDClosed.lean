/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CartanFormula
public import K1Injectivity.CharClass.CohomologyLIXHsliceSouth
public import K1Injectivity.CharClass.LIXChern
public import K1Injectivity.CharClass.LIXChernSliceValueBridge
public import K1Injectivity.CharClass.LIXSlicePoint
public import K1Injectivity.CharClass.LemmaTwoGlue
public import K1Injectivity.CharClass.LemmaTwoStepDLix
public import K1Injectivity.CharClass.LemmaTwoStepDPinned

/-! # Step D's data over one hypothesis, and Lemma 2 over two -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass

open CategoryTheory
open scoped Matrix
open K1Injectivity.STW59
open K1Injectivity.Singular

noncomputable section

set_option linter.unusedSectionVars false

variable {ℓ : ℕ}

/-! ## 1. The one hypothesis, named -/

/-- **The value of the Chern classes on the south slice.** -/
def LixSliceValue (dd : Fin ℓ → ℕ)
    (G : baseM dd → Matrix (VIdx dd) (VIdx dd) ℂ) (hGc : Continuous G)
    (hGu : ∀ m, IsCornerUnitary (Vmat m) (G m))
    (gen : Fin ℓ → TotalH (KnTwo.YTop (baseY dd))) : Prop :=
  KnTwo.ChernSliceValue (baseY dd)
    (LH.chernOf
      (Bundle.comap
        (lixSliceMap dd _root_.K1Injectivity.CharClass.southPole negEThree)
        (lixBundle G hGc hGu))
      (lixRank dd)
      (fun y => rank_lixBundle G hGc hGu
        (lixSliceMap dd _root_.K1Injectivity.CharClass.southPole negEThree y))
      (LH.one_le_lixRank dd)) gen dd

/-! ## 2. Moving the slice point -/

/-- **The slice value at one point gives it at an equal point.**  Stated with the
rank hypothesis for the whole bundle, as `hslice_of_chernSliceValue_south` states
it, so that both sides derive the restricted rank the same way. -/
theorem chernSliceValue_congr_point (dd : Fin ℓ → ℕ) (p1 : ↥sphereOne)
    (q : Bundle (↥sphereOne × baseM dd) (VIdx dd ⊕ VIdx dd)) (s : ℕ)
    (hs : ∀ x, q.rank x = s) (hs1 : 1 ≤ s)
    (gen : Fin ℓ → TotalH (KnTwo.YTop (baseY dd)))
    {u u' : ↥(unitVectors (Fin 3))} (h : u = u')
    (hval : KnTwo.ChernSliceValue (baseY dd)
      (LH.chernOf (Bundle.comap (lixSliceMap dd p1 u) q) s
        (fun y => hs (lixSliceMap dd p1 u y)) hs1) gen dd) :
    KnTwo.ChernSliceValue (baseY dd)
      (LH.chernOf (Bundle.comap (lixSliceMap dd p1 u') q) s
        (fun y => hs (lixSliceMap dd p1 u' y)) hs1) gen dd := by
  subst h
  exact hval

/-! ## 3. Step D's data over the slice value -/

/-- **Step D's data at the mapping torus, over one hypothesis.**

`WuStepDLix` is a structure rather than a proposition, so this and the two staged
forms below are definitions. -/
def wuStepDLix_of_chernSliceValue (dd : Fin ℓ → ℕ)
    (G : baseM dd → Matrix (VIdx dd) (VIdx dd) ℂ) (hGc : Continuous G)
    (hGu : ∀ m, IsCornerUnitary (Vmat m) (G m))
    (gen : Fin ℓ → TotalH (KnTwo.YTop (baseY dd)))
    (hval : LixSliceValue dd G hGc hGu gen) :
    WuStepDLix dd
      (lixChernOf (lixChern dd) (mappingTorus Vmat G circHoriz circHeight)) := by
  refine WuStepDPinned.toWuStepDLix (G := G) (hGc := hGc) (hGu := hGu)
    (WuStepDSlice.toWuStepDPinned (G := G) (hGc := hGc) (hGu := hGu) ⟨gen, ?_⟩)
  refine hslice_of_chernSliceValue_south dd
    (unitVectorsThreeHomeoSphere negEThree)
    (mappingTorus Vmat G circHoriz circHeight)
    (continuous_mappingTorus_lix hGc) (isStarProjection_mappingTorus_lix hGu)
    (lixRank dd) (LH.one_le_lixRank dd) (fun x => rank_lixBundle G hGc hGu x)
    (lixChernOf (lixChern dd) (mappingTorus Vmat G circHoriz circHeight))
    (fun k => lixChernOf_mappingTorus (lixChern dd) hGc hGu k) gen ?_
  exact chernSliceValue_congr_point dd
    _root_.K1Injectivity.CharClass.southPole (lixBundle G hGc hGu)
    (lixRank dd) (fun x => rank_lixBundle G hGc hGu x) (LH.one_le_lixRank dd) gen
    unitVectorsThreeHomeoSphere_symm_apply_negEThree.symm hval

end

end CharClass
end K1Injectivity
