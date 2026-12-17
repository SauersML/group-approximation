/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LerayHirschChartBundleGen

/-! # The chart step from a homeomorphism, not an isomorphism of bundles -/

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

/-- **The isomorphism of situations, from a homeomorphism.**  No bundle isomorphism
is involved; `projOverHomeo` is composed with whatever trivialisation of the
restricted projective bundle the caller has. -/
def chartProdIsoOfHomeo (p : Bundle X ι) (U : Opens (TopCat.of X)) (r : ℕ)
    (h : Proj (p.restrictTo ((U : Opens (TopCat.of X)) : Set X))
      ≃ₜ ↥((U : Opens (TopCat.of X)) : Set X) × CP r) :
    opSpace (opensComap (projMapOf p) U)
      ≅ TopCat.of (↥((U : Opens (TopCat.of X)) : Set X) × CP r) :=
  TopCat.isoOfHomeo
    ((projOverHomeo p ((U : Opens (TopCat.of X)) : Set X)).symm.trans h)

/-- **The chart step at general rank, from a homeomorphism over the base.** -/
theorem LHOver_chart_of_homeo (p : Bundle X ι) (U : Opens (TopCat.of X)) (r : ℕ)
    (hr : 1 ≤ r)
    (h : Proj (p.restrictTo ((U : Opens (TopCat.of X)) : Set X))
      ≃ₜ ↥((U : Opens (TopCat.of X)) : Set X) × CP r)
    (hbase : ∀ z, (h z).1 = projPi (p.restrictTo ((U : Opens (TopCat.of X)) : Set X)) z)
    (hfree : HasFreeTuple (KnCP.cpFst ↥((U : Opens (TopCat.of X)) : Set X) r)
      (pull (KnCP.cpSnd ↥((U : Opens (TopCat.of X)) : Set X) r) 2 (cpGen r hr)) (r + 1))
    (ξ : Hmod2 (TopCat.of (Proj p)) 2)
    (hξ : pull (chartProdIsoOfHomeo p U r h).hom 2
        (pull (KnCP.cpSnd ↥((U : Opens (TopCat.of X)) : Set X) r) 2 (cpGen r hr))
      = lhClass (projMapOf p) ξ U) :
    LHOver (projMapOf p) ξ (r + 1) U :=
  LHOver_of_prodIso (projMapOf p) ξ U r hr _ hfree (Iso.refl (opSpace U))
    (chartProdIsoOfHomeo p U r h)
    (TopCat.hom_ext (ContinuousMap.ext fun z =>
      hbase ((projOverHomeo p ((U : Opens (TopCat.of X)) : Set X)).symm z))) hξ

end

end LH
end CharClass
end K1Injectivity
