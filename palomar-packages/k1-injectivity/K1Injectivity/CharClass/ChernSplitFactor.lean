/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.BundleSplitCover
public import K1Injectivity.CharClass.LerayHirschChartClassGen

/-! # On its own open set, the tautological line is the summand -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass

open CategoryTheory
open K1Injectivity.CharClass.Bundle
open K1Injectivity.CharClass.LH
open K1Injectivity.CharClass.CPn

noncomputable section

variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The Euler class of a line bundle, taken at the same index as `tautEulerOf`, so
that the two can be compared without a reindexing. -/
def lineEulerOf (q : Bundle X ι) (hq : ∀ x, (q x).trace = 1) : Hmod2 (TopCat.of X) 2 :=
  eulerOfBundle (show 1 ≤ 1 + tautCardOf ι by omega)
    (pushforward (tautEmbOf ι) (tautEmbOf_injective ι) q)
    (trace_pushforward_one (tautEmbOf ι) (tautEmbOf_injective ι) q hq)

/-- An isomorphism of bundles is carried along a pushforward of the index. -/
def pushforwardBundleIso {κ : Type} [Fintype κ] [DecidableEq κ] {A B : Bundle X ι}
    (f : ι → κ) (hf : Function.Injective f) (e : BundleIso A B) :
    BundleIso (pushforward f hf A) (pushforward f hf B) :=
  ((pushforwardIso f hf A).symm.trans e).trans (pushforwardIso f hf B)

/-- **On `lineOpenSet p q` the two Euler classes agree.** -/
theorem eulerOf_restrict_eq (p q : Bundle X ι) (hq : ∀ x, (q x).trace = 1) :
    lineEulerOf (Bundle.restrictTo (tautLine p) (lineOpenSet p q))
        (fun y => trace_tautLine p (y : Proj p))
      = lineEulerOf (Bundle.restrictTo (comap (projPi p) q) (lineOpenSet p q))
        (fun y => hq (projPi p (y : Proj p))) :=
  eulerOfBundle_eq_of_bundleIso (show 1 ≤ 1 + tautCardOf ι by omega) _ _ _ _
    (pushforwardBundleIso (tautEmbOf ι) (tautEmbOf_injective ι)
      (tautLineIsoSummand p q hq))

end

end CharClass
end K1Injectivity
