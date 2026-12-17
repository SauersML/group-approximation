/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CohomologyChartFlat

/-! # Two unconditional components of the flatness loop -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Limits TopologicalSpace
open K1Injectivity.Singular
open K1Injectivity.STW59
open K1Injectivity.CharClass.CPn

namespace K1Injectivity.CharClass

noncomputable section

namespace KnCP

variable (U : Type) [TopologicalSpace U] (d : ℕ)

/-! ## The bottom of the loop -/

set_option maxHeartbeats 1000000 in
/-- At `d = 0` the punctured piece is the base: `ℂP^0` is a point. -/
theorem exists_pull_cpPrSub_punct_zero (k : ℕ)
    (w : Hmod2 (TopCat.of ↥(punctUSet U 0)) k) :
    ∃ c : Hmod2 (TopCat.of U) k, pull (cpPrSub U 0 (punctUSet U 0)) k c = w := by
  obtain ⟨y, hy⟩ : ∃ y : Hmod2 (TopCat.of (U × CP 0)) k,
      pull (cmap (punctHomotopyEquiv U 0).toFun) k y = w :=
    ⟨(punctPullEquiv U 0 k).symm w, (punctPullEquiv U 0 k).apply_symm_apply w⟩
  obtain ⟨c, hc⟩ : ∃ c : Hmod2 (TopCat.of U) k,
      pull (fstMap U (CP 0)) k c = y := by
    refine ⟨(cohProdContractible U (CP 0) k).symm y, ?_⟩
    rw [← cohProdContractible_apply]
    exact (cohProdContractible U (CP 0) k).apply_symm_apply y
  refine ⟨c, ?_⟩
  rw [← hy, ← hc, pull_punctHE_prU]

set_option maxHeartbeats 1000000 in
/-- **Flatness at the bottom of the loop.** -/
theorem exists_flat_zero (k : ℕ) (w : Hmod2 (TopCat.of ↥(punctUSet U 0)) k) :
    ∃ e : Hmod2 (TopCat.of U) k,
      (mvResWV (chartU U 0) (punctU U 0) (cp_sup U 0) k).hom w
        = pull (cpPrSub U 0 (interUSet U 0)) k e := by
  obtain ⟨c, hc⟩ := exists_pull_cpPrSub_punct_zero U k w
  refine ⟨c, ?_⟩
  rw [← hc, mvResWV_eq_pull, cohPullback_apply_eq, ← pull_comp,
    subInclusion_comp_cpPrSub]

end KnCP

end

end K1Injectivity.CharClass
