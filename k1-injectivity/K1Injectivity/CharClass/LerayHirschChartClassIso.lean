/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LerayHirschChartClassGen
public import K1Injectivity.CharClass.LerayHirschChartHomeo

/-! # The class identification, at an arbitrary isomorphism of situations -/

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
open K1Injectivity.CharClass.CPn

noncomputable section

variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The class identification, at any isomorphism of situations.**  Under an
isomorphism of the part over `U` with a product, compatible with the projection to
`ℂP^r` and with the tautological lines, the tautological class restricts to the
pulled-back generator. -/
theorem pull_prodIso_cpGen (p : Bundle X ι) (U : Opens (TopCat.of X)) (r : ℕ)
    (hr : 1 ≤ r)
    (E : opSpace (opensComap (projMapOf p) U)
      ≅ TopCat.of (↥((U : Opens (TopCat.of X)) : Set X) × CP r))
    (chartCP : C(↥(opSpace (opensComap (projMapOf p) U)), CP r))
    (hchart : cmap chartCP = E.hom ≫ KnCP.cpSnd _ r)
    (chartIncl : C(↥(opSpace (opensComap (projMapOf p) U)), Proj p))
    (hincl : LH.opIncl (opensComap (projMapOf p) U) = cmap chartIncl)
    (hrc : r ≤ tautCardOf ι)
    (etaut : BundleIso (comap chartIncl (tautLine p)) (comap chartCP (cpTaut r))) :
    pull E.hom 2
        (pull (KnCP.cpSnd ↥((U : Opens (TopCat.of X)) : Set X) r) 2 (cpGen r hr))
      = lhClass (projMapOf p) (tautEulerOf p) U := by
  have hL : pull E.hom 2
        (pull (KnCP.cpSnd ↥((U : Opens (TopCat.of X)) : Set X) r) 2 (cpGen r hr))
      = eulerOfBundle hr (comap chartCP (cpTaut r))
          (fun w => trace_cpTaut r (chartCP w)) := by
    rw [eulerOfBundle_comap, ← eulerOfBundle_cpTaut r hr, hchart, pull_comp]
  have hR : lhClass (projMapOf p) (tautEulerOf p) U
      = eulerOfBundle (show 1 ≤ 1 + tautCardOf ι by omega)
          (pushforward (tautEmbOf ι) (tautEmbOf_injective ι)
            (comap chartIncl (tautLine p)))
          (fun w => trace_pushforward_one (tautEmbOf ι) (tautEmbOf_injective ι)
            (tautLine p) (trace_tautLine p) (chartIncl w)) := by
    rw [lhClass, hincl, tautEulerOf, ← eulerOfBundle_comap]
    rfl
  rw [hL, hR]
  exact (eulerOfBundle_pushforward_eq_of_bundleIso' r (1 + tautCardOf ι - r)
    (1 + tautCardOf ι) (by omega) hr
    (comap chartIncl (tautLine p)) (comap chartCP (cpTaut r)) etaut
    (fun w => trace_cpTaut r (chartCP w)) (tautEmbOf_injective ι) _).symm

end

end LH
end CharClass
end K1Injectivity
