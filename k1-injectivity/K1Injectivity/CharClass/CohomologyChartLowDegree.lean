/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CohomologyChartInduction

/-! # The projection of `U × ℂP^d` below degree two -/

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

/-! ## 1. Injectivity, in every degree -/

/-- A point of the fibre gives a section of the projection, at any rank. -/
def cpSliceGen (p : CP d) : TopCat.of U ⟶ TopCat.of (U × CP d) :=
  cmap (ContinuousMap.prodMk (ContinuousMap.id U) (ContinuousMap.const U p))

theorem cpSliceGen_comp_cpFst (p : CP d) :
    cpSliceGen U d p ≫ cpFst U d = 𝟙 (TopCat.of U) := rfl

/-- **Pullback along the projection is injective in every degree**, at any rank.
This is a section, not a Künneth statement, so it costs nothing. -/
theorem pull_cpFst_injective (k : ℕ) : Function.Injective (pull (cpFst U d) k) := by
  obtain ⟨p⟩ := nonempty_CPtop d
  intro c₁ c₂ hc
  have h := congrArg (pull (cpSliceGen U d p) k) hc
  rwa [← pull_comp, ← pull_comp, cpSliceGen_comp_cpFst, pull_id, pull_id] at h

/-! ## 2. Surjectivity below degree two -/

set_option maxHeartbeats 1000000 in
/-- **Below degree two every class is pulled back from the base**, at any rank.
The induction is on the fibre dimension; the step is the injectivity of the
restriction to the punctured piece below `2d+2`, and `0` and `1` are below that
for every `d`. -/
theorem exists_pull_cpFst_of_lt (k : ℕ) (hk : k < 2) :
    ∀ z : Hmod2 (TopCat.of (U × CP d)) k,
      ∃ a : Hmod2 (TopCat.of U) k, z = pull (cpFst U d) k a := by
  induction d with
  | zero =>
    intro z
    refine ⟨(cohProdContractible U (CP 0) k).symm z, ?_⟩
    have h := (cohProdContractible U (CP 0) k).apply_symm_apply z
    rw [cohProdContractible_apply] at h
    exact h.symm
  | succ e ih =>
    intro z
    obtain ⟨w', hw'⟩ : ∃ w', pull (cmap (punctHomotopyEquiv U e).toFun) k w'
        = (mvResV (chartU U e) (punctU U e) (cp_sup U e) k).hom z :=
      ⟨(punctPullEquiv U e k).symm _, (punctPullEquiv U e k).apply_symm_apply _⟩
    obtain ⟨a, ha⟩ := ih w'
    refine ⟨a, ?_⟩
    have hV : (mvResV (chartU U e) (punctU U e) (cp_sup U e) k).hom
        (z + pull (cpPrU U e) k a) = 0 := by
      rw [map_add, mvResV_pull_cpPrU, ← hw', ha, pull_punctHE_prU, add_self_eq_zero_two]
    have hzero := eq_zero_of_mvResV_eq_zero_of_lt U e k (by omega) _ hV
    have hcg := congrArg (fun t => t + pull (cpPrU U e) k a) hzero
    simpa only [add_assoc, add_self_eq_zero_two, add_zero, zero_add] using hcg

end KnCP

end

end K1Injectivity.CharClass
