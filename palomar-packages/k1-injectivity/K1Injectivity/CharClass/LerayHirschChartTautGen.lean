/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.BundleChartTaut
public import K1Injectivity.CharClass.LerayHirschChartClassIso
public import K1Injectivity.CharClass.LerayHirschTrivOpen

/-! # The class identification at a trivialising chart -/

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

/-- The inclusion of the part of `P(q)` lying over `U`. -/
def chartInclOf (q : Bundle X ι) (U : Opens (TopCat.of X)) :
    C(↥(opSpace (opensComap (projMapOf q) U)), Proj q) :=
  ⟨Subtype.val, continuous_subtypeVal⟩

/-- That part, identified with the projectivisation of the restriction. -/
def chartProjOf (q : Bundle X ι) (U : Opens (TopCat.of X)) :
    C(↥(opSpace (opensComap (projMapOf q) U)),
      Proj (q.restrictTo ((U : Opens (TopCat.of X)) : Set X))) :=
  ⟨(projOverHomeo q ((U : Opens (TopCat.of X)) : Set X)).symm,
    (projOverHomeo q ((U : Opens (TopCat.of X)) : Set X)).symm.continuous⟩

/-- The `ℂP^d` component of the chart, on the part over `U`. -/
def chartCPOf (q : Bundle X ι) (x₀ : X) (U : Opens (TopCat.of X))
    (hV : ((U : Opens (TopCat.of X)) : Set X) ⊆ trivSet q x₀) (d : ℕ)
    (hr : q.rank x₀ = d + 1) :
    C(↥(opSpace (opensComap (projMapOf q) U)), CP d) :=
  (_root_.K1Injectivity.CharClass.Bundle.chartCP q x₀
    ((U : Opens (TopCat.of X)) : Set X) hV d hr).comp (chartProjOf q U)

/-- **The tautological lines agree, at every rank.** -/
def chartTautIsoGen (q : Bundle X ι) (x₀ : X) (U : Opens (TopCat.of X))
    (hV : ((U : Opens (TopCat.of X)) : Set X) ⊆ trivSet q x₀) (d : ℕ)
    (hr : q.rank x₀ = d + 1) :
    BundleIso (comap (chartInclOf q U) (tautLine q))
      (comap (chartCPOf q x₀ U hV d hr) (cpTaut d)) :=
  comapIso (chartProjOf q U)
    (_root_.K1Injectivity.CharClass.Bundle.tautLineIsoChartCP q x₀
      ((U : Opens (TopCat.of X)) : Set X) hV d hr)

end

end LH
end CharClass
end K1Injectivity
