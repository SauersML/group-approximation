/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LerayHirschGradedIso
public import K1Injectivity.CharClass.ThomBridgeTotal

/-! # Leray–Hirsch on the hyperplane, and the Thom data over one class restriction -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open K1Injectivity.Singular

namespace K1Injectivity.CharClass

noncomputable section

namespace ThomChernDeg

open LH

set_option linter.unusedSectionVars false

variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## 1. The hyperplane as a total space over the base -/

/-- The hyperplane, identified with `P(p)`. -/
def hyperIso [CompactSpace X] [T2Space X] (p : Bundle X ι) :
    TopCat.of ↥(Set.range (Bundle.projIncl p)) ≅ TopCat.of (Bundle.Proj p) :=
  TopCat.isoOfHomeo (Bundle.projInclHomeoRange p).symm

/-- The projection of the hyperplane: the projection of `P(p⊕1)`, restricted. -/
def hyperProj (p : Bundle X ι) :
    TopCat.of ↥(Set.range (Bundle.projIncl p)) ⟶ TopCat.of X :=
  sInclusion (Set.range (Bundle.projIncl p) :
      Set ↥(TopCat.of (Bundle.Proj p.plusOne))) ≫ projMapOf p.plusOne

/-- **The identification lies over the base.**  `projIncl` changes only the matrix
coordinate, so both sides read the same first coordinate. -/
theorem hyperIso_hom_comp [CompactSpace X] [T2Space X] (p : Bundle X ι) :
    (hyperIso p).hom ≫ projMapOf p = hyperProj p := by
  apply TopCat.Hom.ext
  refine ContinuousMap.ext fun w => ?_
  show Bundle.projPi p ((Bundle.projInclHomeoRange p).symm w)
      = Bundle.projPi p.plusOne (w : Bundle.Proj p.plusOne)
  have hw : (w : Bundle.Proj p.plusOne)
      = Bundle.projIncl p ((Bundle.projInclHomeoRange p).symm w) := by
    rw [← Bundle.projInclHomeoRange_coe p ((Bundle.projInclHomeoRange p).symm w),
      (Bundle.projInclHomeoRange p).apply_symm_apply]
  rw [hw]
  rfl

end ThomChernDeg

end

end K1Injectivity.CharClass
