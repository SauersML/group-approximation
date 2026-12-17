/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.BundleChartTotal
public import K1Injectivity.CharClass.GysinCover
public import K1Injectivity.CharClass.RelativeExcision
public import K1Injectivity.CharClass.RelativeLocal

/-! # The Thom bridge, steps one and two: down to the total space -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory TopologicalSpace

namespace K1Injectivity.CharClass

noncomputable section

variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The chart-to-total homeomorphism is a map of pairs: it carries the part of the
chart off the zero section onto the complement of the zero section in the total
space. -/
theorem chartExcisedImage (p : Bundle X ι) :
    (Bundle.chartOpensHomeoTotal p) ''
        {z : ↥(Bundle.chartOpensSet p) |
          (z : Bundle.Proj p.plusOne) ∈ Bundle.notZeroOpensSet p}
      = (Subtype.val : Bundle.Total p → X × (ι → ℂ)) ⁻¹' Bundle.puncturedSet p := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (Bundle.chartOpensHomeoTotal_mem_puncturedSet p z).mpr hz
  · intro hw
    refine ⟨(Bundle.chartOpensHomeoTotal p).symm w, ?_,
      (Bundle.chartOpensHomeoTotal p).apply_symm_apply w⟩
    refine (Bundle.chartOpensHomeoTotal_mem_puncturedSet p _).mp ?_
    rw [(Bundle.chartOpensHomeoTotal p).apply_symm_apply]
    exact hw

/-- **Steps one and two of the Thom bridge.**  Excision to the affine chart, then
the chart identified with the total space. -/
def bridgeChart (p : Bundle X ι) (n : ℕ) :
    relCohomology (ZMod 2) (TopCat.of (Bundle.Proj p.plusOne))
        ((Gysin.notZeroOpens p : Opens (TopCat.of (Bundle.Proj p.plusOne)))
          : Set (Bundle.Proj p.plusOne)) n
      ≅ relCohomology (ZMod 2) (TopCat.of (Bundle.Total p))
        ((Subtype.val : Bundle.Total p → X × (ι → ℂ)) ⁻¹' Bundle.puncturedSet p) n :=
  (excisionIso (Gysin.notZeroOpens p) (Gysin.chartOpens p)
      (by rw [sup_comm]; exact Gysin.chartOpens_sup_notZeroOpens p) n).trans
    (relCohomologyCongr (Bundle.chartOpensHomeoTotal p) _ _ (chartExcisedImage p) n)

end

end K1Injectivity.CharClass
