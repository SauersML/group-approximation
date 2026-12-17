/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.ChernEulerSqOne
public import K1Injectivity.CharClass.CohomologyChartSplit
public import K1Injectivity.CharClass.ProjectiveSpaceRingEntry
public import K1Injectivity.CharClass.SteenrodCupOne

/-! # The generation hypothesis, from the ring statement -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass
namespace CPn

open CategoryTheory

noncomputable section

/-- **Cupping with the generator is surjective**, given that the powers up to the
dimension are nonzero. -/
theorem cpGenHyp_of_cupPowE_ne_zero (d : ℕ)
    (hne : ∀ (hd : 1 ≤ d) (m : ℕ), m ≤ d → cupPowE (cpGen d hd) m ≠ 0) :
    KnCP.CPGenHyp d := by
  intro hd k c
  by_cases hk : ∃ j : ℕ, 2 + k = 2 * (j + 1) ∧ j + 1 ≤ d
  · obtain ⟨j, he, hjd⟩ := hk
    have hkj : k = 2 * j := by omega
    subst hkj
    rcases eq_zero_or_eq_cupPowE_cpGen_of_ne d hd hjd (hne hd (j + 1) hjd)
      (cohCast he c) with h0 | h1
    · exact ⟨0, by rw [cup_zero]; exact (cohCast_eq_zero_iff he c).mp h0⟩
    · refine ⟨cupPowE (cpGen d hd) j, ?_⟩
      have h2 : c = cohCast he.symm (cupPowE (cpGen d hd) (j + 1)) := by
        rw [← h1, cohCast_cohCast, cohCast_self]
      rw [h2]
      show cohCast he.symm (cup (cupPowE (cpGen d hd) j) (cpGen d hd)) = _
      rw [cup_comm, cohCast_cohCast]
      exact cohCast_self _ _
  · refine ⟨0, ?_⟩
    rw [cup_zero]
    refine eq_zero_CP_of_ne d (2 + k) ?_ c
    intro n hn hcontra
    exact hk ⟨n - 1, by omega, by omega⟩

end

end CPn
end CharClass
end K1Injectivity
