/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.BundleGysinData
public import K1Injectivity.CharClass.GysinCover
public import K1Injectivity.CharClass.GysinPair
public import K1Injectivity.CharClass.GysinSphere
public import K1Injectivity.CharClass.MayerVietorisSequence

/-! # The pair of restrictions is bijective in the Gysin range -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass
namespace Gysin

open CategoryTheory TopologicalSpace
open K1Injectivity.STW59

noncomputable section

/-- **The intersection of the Gysin cover is the odd sphere.** -/
def gysinInterHomotopyEquivUnitVectors (d : ℕ) :
    ContinuousMap.HomotopyEquiv
      ↥(mvInter (chartOpens (cpTaut d)) (notZeroOpens (cpTaut d)))
      ↥(unitVectors (Fin (d + 1))) :=
  (Bundle.interHomotopyEquivSphere (cpTaut d)).trans
    (Bundle.sphereCpTautHomeo d).toHomotopyEquiv

/-- The intersection has the cohomology of `S^{2d+1}`. -/
theorem hasSphereCohomology_gysinInter (d : ℕ) :
    HasSphereCohomology
      (mvInter (chartOpens (cpTaut d)) (notZeroOpens (cpTaut d)))
      (2 * d + 1) := by
  refine HasSphereCohomology.of_linearEquiv
    (fun k => (pullEquivOfHomotopyEquiv (gysinInterHomotopyEquivUnitVectors d) k).symm) ?_
  exact hasSphereCohomology_unitVectors d

/-- **The pair of restrictions is bijective in the Gysin range.**  Degree `2m+2` for
`m < d`, which is where the intersection is acyclic; at `m = d` the intersection's
top class appears and the statement is false. -/
theorem bijective_resPair_cpTaut (d m : ℕ) (hm : m < d) :
    Function.Bijective
      (fun z : Hmod2 (TopCat.of (Bundle.Proj (cpTaut d).plusOne)) (2 * m + 2) =>
        ((mvSequence (chartOpens (cpTaut d)) (notZeroOpens (cpTaut d))
            (chartOpens_sup_notZeroOpens (cpTaut d))).resU (2 * m + 2) z,
          (mvSequence (chartOpens (cpTaut d)) (notZeroOpens (cpTaut d))
            (chartOpens_sup_notZeroOpens (cpTaut d))).resV (2 * m + 2) z)) := by
  have hW := hasSphereCohomology_gysinInter d
  exact bijective_resPair _ (2 * m + 1)
    (fun w => hW.2.2 (2 * m + 1) (by omega) (by omega) w)
    (fun w => hW.2.2 (2 * m + 2) (by omega) (by omega) w)

end

end Gysin
end CharClass
end K1Injectivity
