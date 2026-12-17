/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.BundleLocalOn
public import K1Injectivity.CharClass.LerayHirschBundle
public import K1Injectivity.CharClass.LerayHirschChartHomeo
public import K1Injectivity.CharClass.LerayHirschRankOne

/-! # The chart step over a trivialising open -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace K1Injectivity
namespace CharClass
namespace LH

open CategoryTheory TopologicalSpace
open K1Injectivity.STW59
open K1Injectivity.CharClass.Bundle

noncomputable section

variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Cutting a trivialising set down leaves it inside the trivialising set, which is
what the cover induction needs. -/
theorem trivInter_subset (q : Bundle X ι) (x₀ : X) (W : Opens (TopCat.of X)) :
    ((trivOpen q x₀ ⊓ W : Opens (TopCat.of X)) : Set X) ⊆ trivSet q x₀ := by
  intro x hx
  exact hx.1

/-- **The chart step over a trivialising open**, with everything discharged except
the class identification. -/
theorem LHOver_trivOpen (q : Bundle X ι) (x₀ : X) (W : Opens (TopCat.of X)) (d : ℕ)
    (hrank : q.rank x₀ = d + 1 + 1)
    (hξ : pull (chartProdIsoOfHomeo q (trivOpen q x₀ ⊓ W) (d + 1)
          (projTrivStdOn q x₀
            ((trivOpen q x₀ ⊓ W : Opens (TopCat.of X)) : Set X)
            (trivInter_subset q x₀ W) (d + 1) hrank)).hom 2
        (pull (KnCP.cpSnd
          ↥((trivOpen q x₀ ⊓ W : Opens (TopCat.of X)) : Set X) (d + 1)) 2
          (cpGen (d + 1) (by omega)))
      = lhClass (projMapOf q) (tautEulerOf q) (trivOpen q x₀ ⊓ W)) :
    LHOver (projMapOf q) (tautEulerOf q) (d + 2) (trivOpen q x₀ ⊓ W) :=
  LHOver_chart_of_homeo q (trivOpen q x₀ ⊓ W) (d + 1) (by omega)
    (projTrivStdOn q x₀ _ (trivInter_subset q x₀ W) (d + 1) hrank)
    (fun z => projTrivStdOn_over_base q x₀ _ (trivInter_subset q x₀ W) (d + 1)
      hrank z)
    (hasFreeTuple_cpProd _ d (by omega)) (tautEulerOf q) hξ

end

end LH
end CharClass
end K1Injectivity
