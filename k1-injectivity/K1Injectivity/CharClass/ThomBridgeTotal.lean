/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LerayHirschCompact
public import K1Injectivity.CharClass.ThomBridgeChart
public import K1Injectivity.CharClass.ThomBridgeHyperplane
public import K1Injectivity.CharClass.ThomDataFromLH

/-! # The Thom bridge, assembled, and the Thom data on the total-space pair -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory TopologicalSpace
open K1Injectivity.Singular

namespace K1Injectivity.CharClass

noncomputable section

namespace ThomChernDeg

open LH

set_option linter.unusedSectionVars false

variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## 1. The composite bridge -/

/-- **The Thom bridge.**  The relative group of the vector-bundle pair is the
relative group of the projectivisation pair, in every degree. -/
def bridgeTotal [CompactSpace X] [T2Space X] (p : Bundle X ι) (n : ℕ) :
    ↥(relCohomology (ZMod 2) (TopCat.of (Bundle.Total p))
        ((Subtype.val : Bundle.Total p → X × (ι → ℂ)) ⁻¹' Bundle.puncturedSet p) n)
      ≃ₗ[ZMod 2] ↥(relCohomology (ZMod 2) (TopCat.of (Bundle.Proj p.plusOne))
        (Set.range (Bundle.projIncl p)) n) :=
  LinearEquiv.trans (bridgeChart p n).symm.toLinearEquiv
    (LinearEquiv.ofBijective
      (relPullback (ZMod 2) (𝟙 (TopCat.of (Bundle.Proj p.plusOne)))
        (fun _ hx => range_projIncl_subset_notZero p hx) n).hom
      (bridgeHyperplane p (hyperplane_hsub p) n))

end ThomChernDeg

end

end K1Injectivity.CharClass
