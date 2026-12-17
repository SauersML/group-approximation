/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.BundleProjInclRange
public import K1Injectivity.CharClass.BundleTautRestrict
public import K1Injectivity.CharClass.ChernOfInvariance
public import K1Injectivity.Singular.AlexanderWhitneyChainMapMore
public import K1Injectivity.Singular.AlexanderWhitneyFaceMapsMore
public import K1Injectivity.Singular.CupProductMore
public import K1Injectivity.Singular.Homotopy
public import K1Injectivity.Singular.SmallChainsMore

/-! # The tautological class along the hyperplane inclusion -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass
namespace LH

open CategoryTheory
open K1Injectivity.Singular
open K1Injectivity.CharClass.Bundle

noncomputable section

set_option linter.unusedSectionVars false

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **A map that carries the tautological line to the tautological line carries the
class to the class.**

The isomorphism may change the index type, and in the two applications it does:
the hyperplane inclusion changes `ι` to `ι ⊕ Unit`.  That is why this cannot be
`eulerOfBundle_pushforward_congr`, which fixes the target `Fin`, and why it is
`CPn.eulerOfBundle_pushforward_iso`, which does not. -/
theorem pull_tautEulerOf_of_iso (a : Bundle X ι) (b : Bundle Y κ)
    (h : C(Proj b, Proj a))
    (e : BundleIso (comap h (tautLine a)) (tautLine b)) :
    pull (cmap h) 2 (tautEulerOf a) = tautEulerOf b := by
  have hcomap := eulerOfBundle_comap (show 1 ≤ 1 + tautCardOf ι by omega)
    (pushforward (tautEmbOf ι) (tautEmbOf_injective ι) (tautLine a))
    (CPn.trace_pushforward_one (tautEmbOf ι) (tautEmbOf_injective ι) (tautLine a)
      (trace_tautLine a))
    h
  refine hcomap.symm.trans ?_
  exact CPn.eulerOfBundle_pushforward_iso (1 + tautCardOf ι) (1 + tautCardOf κ)
    (by omega) (by omega) (comap h (tautLine a)) (tautLine b)
    (fun z => trace_tautLine a _) (trace_tautLine b) e
    (tautEmbOf_injective ι) (tautEmbOf_injective κ)

/-- **The hyperplane carries the class to the class**, at `Proj p`. -/
theorem pull_projIncl_tautEulerOf (p : Bundle X ι) :
    pull (cmap (projIncl p)) 2 (tautEulerOf p.plusOne) = tautEulerOf p :=
  pull_tautEulerOf_of_iso p.plusOne p (projIncl p) (tautRestrictIso p)

/-- **`ξ'`**: the tautological class of `P(p)`, carried to the hyperplane in its
subspace presentation. -/
def tautEulerRange [CompactSpace X] [T2Space X] (p : Bundle X ι) :
    Hmod2 (TopCat.of ↥(Set.range (projIncl p))) 2 :=
  pull (cmap (⟨(projInclHomeoRange p).symm, (projInclHomeoRange p).symm.continuous⟩ :
    C(↥(Set.range (projIncl p)), Proj p))) 2 (tautEulerOf p)

/-- The tautological class of `P(p ⊕ 1)` restricts to `tautEulerRange p` on the hyperplane. -/
theorem pull_sInclusion_tautEulerOf [CompactSpace X] [T2Space X] (p : Bundle X ι) :
    pull (sInclusion (Set.range (projIncl p))) 2 (tautEulerOf p.plusOne)
      = tautEulerRange p := by
  have hmap :
      (cmap (⟨(projInclHomeoRange p).symm, (projInclHomeoRange p).symm.continuous⟩ :
        C(↥(Set.range (projIncl p)), Proj p))) ≫ cmap (projIncl p)
        = sInclusion (X := TopCat.of (Proj p.plusOne)) (Set.range (projIncl p)) := by
    apply TopCat.Hom.ext
    refine ContinuousMap.ext fun w => ?_
    exact (projInclHomeoRange_coe p ((projInclHomeoRange p).symm w)).symm.trans
      (congrArg Subtype.val ((projInclHomeoRange p).apply_symm_apply w))
  simp only [tautEulerRange]
  rw [← pull_projIncl_tautEulerOf p, ← pull_comp, hmap]

end

end LH
end CharClass
end K1Injectivity
