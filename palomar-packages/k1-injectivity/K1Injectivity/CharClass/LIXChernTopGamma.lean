/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.ChernGammaComponent
public import K1Injectivity.CharClass.LIXChernValue
public import K1Injectivity.CharClass.LIXThomClassTerm
public import K1Injectivity.CharClass.LerayHirschGammaIso

/-! # The top Chern class as a coefficient -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open K1Injectivity.STW59
open K1Injectivity.Singular

namespace K1Injectivity.CharClass

noncomputable section

open ThomChernDeg LH

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {dd : Fin ℓ → ℕ} {G : baseM dd → Matrix (VIdx dd) (VIdx dd) ℂ}

theorem lixChern_top_eq_gamma (hGc : Continuous G)
    (hGu : ∀ m, IsCornerUnitary (Vmat m) (G m))
    (hcont : Continuous (mappingTorus Vmat G circHoriz circHeight))
    (hproj : ∀ p, IsStarProjection (mappingTorus Vmat G circHoriz circHeight p)) :
    lixChern dd (mappingTorus Vmat G circHoriz circHeight) hcont hproj (lixRank dd)
      = (lixLHhyper hGc hGu).gamma (lixRank dd) := by
  refine (lixChern_mappingTorus G hGc hGu hcont hproj (lixRank dd)).trans ?_
  refine (LH.component_chern_eq_gamma
    (lerayHirschGraded_compact (lixBundle G hGc hGu) (lixRank dd)
      (rank_lixBundle G hGc hGu) (one_le_lixRank_dd dd)) (lixRank dd)).trans ?_
  exact LH.gamma_of_iso (hyperIso (lixBundle G hGc hGu))
    (projMapOf (lixBundle G hGc hGu)) (hyperProj (lixBundle G hGc hGu))
    (hyperIso_hom_comp (lixBundle G hGc hGu)) (tautEulerOf (lixBundle G hGc hGu))
    (tautEulerRange (lixBundle G hGc hGu)) rfl
    (lerayHirschGraded_compact (lixBundle G hGc hGu) (lixRank dd)
      (rank_lixBundle G hGc hGu) (one_le_lixRank_dd dd)) (lixRank dd)

end

end K1Injectivity.CharClass
