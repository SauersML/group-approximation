/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CohomologyChartTop

/-! # Surjectivity of the restriction to the punctured piece -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Limits TopologicalSpace
open K1Injectivity.Singular
open K1Injectivity.Singular.AlexanderWhitney
open K1Injectivity.STW59
open K1Injectivity.CharClass.CPn

namespace K1Injectivity.CharClass

noncomputable section

namespace KnCP

variable (U : Type) [TopologicalSpace U] (d : ℕ)

/-- **Below the sphere dimension the intersection is all pullbacks.** -/
theorem exists_flat_of_lt (k : ℕ) (hk : k < 2 * d + 1)
    (x : Hmod2 (TopCat.of ↥(interUSet U d)) k) :
    ∃ e : Hmod2 (TopCat.of U) k, x = pull (cpPrSub U d (interUSet U d)) k e := by
  obtain ⟨x', hx'⟩ :
      ∃ x', pull (cmap (interHomotopyEquiv U d).toFun) k x' = x :=
    ⟨(interPullEquiv U d k).symm x, (interPullEquiv U d k).apply_symm_apply x⟩
  obtain ⟨e, he⟩ := KnHemi.kunneth_low U (2 * d + 1) k hk x'
  refine ⟨e, ?_⟩
  rw [← hx', he, pull_interHE_prU]

set_option maxHeartbeats 1000000 in
/-- **A class on the punctured piece extends when its restriction to the intersection
is a pullback from the base.** -/
theorem mvResV_surjective_of_flat (k : ℕ)
    (w : Hmod2 (TopCat.of ↥(punctUSet U d)) k) (e : Hmod2 (TopCat.of U) k)
    (he : (mvResWV (chartU U d) (punctU U d) (cp_sup U d) k).hom w
      = pull (cpPrSub U d (interUSet U d)) k e) :
    ∃ z : Hmod2 (cpProdTop U d) k,
      (mvResV (chartU U d) (punctU U d) (cp_sup U d) k).hom z = w := by
  obtain ⟨z, _, hz⟩ := (mvExactSum (chartU U d) (punctU U d) (cp_sup U d) k
    (pull (cpPrSub U d (chartUSet U d)) k e) w).1
    (by rw [mvResWU_pull_cpPrSub, he])
  exact ⟨z, hz⟩

set_option maxHeartbeats 1000000 in
/-- **Surjectivity of the restriction below the sphere dimension.** -/
theorem mvResV_surjective_of_lt (k : ℕ) (hk : k < 2 * d + 1)
    (w : Hmod2 (TopCat.of ↥(punctUSet U d)) k) :
    ∃ z : Hmod2 (cpProdTop U d) k,
      (mvResV (chartU U d) (punctU U d) (cp_sup U d) k).hom z = w := by
  obtain ⟨e, he⟩ := exists_flat_of_lt U d k hk
    ((mvResWV (chartU U d) (punctU U d) (cp_sup U d) k).hom w)
  exact mvResV_surjective_of_flat U d k w e he

end KnCP

end

end K1Injectivity.CharClass
