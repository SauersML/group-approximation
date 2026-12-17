/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.BundleProjInclPairs
public import K1Injectivity.CharClass.ThomBridgeHyperplane
public import K1Injectivity.CharClass.ThomBridgeNaturalHyper

/-! # The hyperplane square at the bundle's own objects -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory TopologicalSpace
open K1Injectivity.Singular

namespace K1Injectivity.CharClass

noncomputable section

variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The inclusion carries the hyperplane to the hyperplane.** -/
theorem projInclOn_range_mapsTo (p : Bundle X ι) (U : Set X)
    (z : Bundle.Proj ((p.restrictTo U).plusOne))
    (hz : z ∈ Set.range (Bundle.projIncl (p.restrictTo U))) :
    Bundle.projInclOn p.plusOne U z ∈ Set.range (Bundle.projIncl p) := by
  obtain ⟨w, rfl⟩ := hz
  exact ⟨Bundle.projInclOn p U w, (Bundle.projInclOn_projIncl p U w).symm⟩

/-- **The hyperplane square at the bundle's own objects.**  All four map-of-pairs
conditions of `relPullback_id_comm` discharged, so `bridgeTotal_natural`'s second
hypothesis is one application. -/
theorem hyperSquare (p : Bundle X ι) (U : Set X) (n : ℕ) :
    (relPullback (ZMod 2) (𝟙 (TopCat.of (Bundle.Proj p.plusOne)))
        (fun _ hz => range_projIncl_subset_notZero p hz) n)
        ≫ relPullback (ZMod 2) (cmap (Bundle.projInclOn p.plusOne U))
          (fun z hz => projInclOn_range_mapsTo p U z hz) n
      = relPullback (ZMod 2) (cmap (Bundle.projInclOn p.plusOne U))
          (fun z hz => (Bundle.projInclOn_mem_notZeroOpensSet_iff p U z).mpr hz) n
        ≫ (relPullback (ZMod 2)
          (𝟙 (TopCat.of (Bundle.Proj (p.restrictTo U).plusOne)))
          (fun _ hz => range_projIncl_subset_notZero (p.restrictTo U) hz) n) :=
  relPullback_id_comm (cmap (Bundle.projInclOn p.plusOne U)) _ _ _ _
    (fun z hz => range_projIncl_subset_notZero p
      (projInclOn_range_mapsTo p U z hz))
    (fun z hz => range_projIncl_subset_notZero p
      (projInclOn_range_mapsTo p U z hz)) n

end

end K1Injectivity.CharClass
