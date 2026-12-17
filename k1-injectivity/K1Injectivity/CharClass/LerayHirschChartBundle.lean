/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.BundleLineTriv
public import K1Injectivity.CharClass.BundleProjOver
public import K1Injectivity.CharClass.LerayHirschChartTwo

/-! # The chart step for a projectivised line bundle -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace K1Injectivity
namespace CharClass
namespace LH

open CategoryTheory TopologicalSpace

noncomputable section

variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The projection of the projectivised sum, as a morphism of spaces. -/
abbrev projMap (p : Bundle X ι) :
    TopCat.of (Bundle.Proj p.plusOne) ⟶ TopCat.of X :=
  cmap (Bundle.projPi p.plusOne)

/-- **The isomorphism of situations over a chart**: the part of the projectivised
sum lying over `U` is `U × ℂP^1`, over `U`. -/
def chartProdIso (p : Bundle X ι) (U : Opens (TopCat.of X))
    (hp : ∀ x : ↥((U : Opens (TopCat.of X)) : Set X),
      ((p.restrictTo ((U : Opens (TopCat.of X)) : Set X)) x).trace = 1)
    (i : ι)
    (hi : ∀ x : ↥((U : Opens (TopCat.of X)) : Set X),
      (p.restrictTo ((U : Opens (TopCat.of X)) : Set X)) x i i ≠ 0) :
    opSpace (opensComap (projMap p) U)
      ≅ KnCP.cpProdTop ↥((U : Opens (TopCat.of X)) : Set X) 0 :=
  TopCat.isoOfHomeo
    ((Bundle.projOverHomeo p.plusOne ((U : Opens (TopCat.of X)) : Set X)).symm.trans
      (Bundle.projPlusOneHomeoCPOne
        (p.restrictTo ((U : Opens (TopCat.of X)) : Set X)) hp i hi))

/-- **Leray–Hirsch over a chart of a line bundle**, once the two classes are
identified. -/
theorem LHOver_two_chart (p : Bundle X ι) (U : Opens (TopCat.of X))
    (hp : ∀ x : ↥((U : Opens (TopCat.of X)) : Set X),
      ((p.restrictTo ((U : Opens (TopCat.of X)) : Set X)) x).trace = 1)
    (i : ι)
    (hi : ∀ x : ↥((U : Opens (TopCat.of X)) : Set X),
      (p.restrictTo ((U : Opens (TopCat.of X)) : Set X)) x i i ≠ 0)
    (ξ : Hmod2 (TopCat.of (Bundle.Proj p.plusOne)) 2)
    (hξ : pull (chartProdIso p U hp i hi).hom 2
        (KnCP.cpTaut ↥((U : Opens (TopCat.of X)) : Set X))
      = lhClass (projMap p) ξ U) :
    LHOver (projMap p) ξ 2 U :=
  LHOver_two_of_prodIso (projMap p) ξ U _ (Iso.refl (opSpace U))
    (chartProdIso p U hp i hi) rfl hξ

end

end LH
end CharClass
end K1Injectivity
