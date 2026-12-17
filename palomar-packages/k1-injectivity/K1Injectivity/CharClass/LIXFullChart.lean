/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LIXProductChart
public import K1Injectivity.CharClass.LemmaTwoTopClass

/-! # The chart at the local model's own coordinates -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace K1Injectivity.CharClass

open K1Injectivity.STW59

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {dd : Fin ℓ → ℕ}

/-! ## 1. The coordinate change -/

theorem finrank_lixProductTarget (dd : Fin ℓ → ℕ) :
    Module.finrank ℝ ((Fin 3 → ℂ) × (∀ j : Fin ℓ, Fin (dd j) → ℂ))
      = Module.finrank ℝ (Fin (lixRank dd) → ℂ) := by
  have hL : Module.finrank ℝ ((Fin 3 → ℂ) × (∀ j : Fin ℓ, Fin (dd j) → ℂ))
      = 6 + ∑ x, dd x * 2 := by
    simp [Module.finrank_prod, Module.finrank_pi_fintype, Complex.finrank_real_complex]
  have hR : Module.finrank ℝ (Fin (lixRank dd) → ℂ) = lixRank dd * 2 := by
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]
  rw [hL, hR, lixRank, ← Finset.sum_mul]
  ring

/-- **The coordinate change**, from the dimension count alone. -/
def lixCoordEquiv (dd : Fin ℓ → ℕ) :
    ((Fin 3 → ℂ) × (∀ j : Fin ℓ, Fin (dd j) → ℂ)) ≃L[ℝ] (Fin (lixRank dd) → ℂ) :=
  ContinuousLinearEquiv.ofFinrankEq (finrank_lixProductTarget dd)

/-! ## 2. The chart at the full rank -/

/-- **The chart of the section at its zero, in the local model's coordinates.** -/
def lixFullChart (dd : Fin ℓ → ℕ) :
    OpenPartialHomeomorph (ChartSrc × (∀ j : Fin ℓ, Fin (dd j) → ℂ))
      (Fin (lixRank dd) → ℂ) :=
  (lixProductChart dd).transHomeomorph (lixCoordEquiv dd).toHomeomorph

theorem zero_mem_lixFullChart_source :
    ((0, 0) : ChartSrc × (∀ j : Fin ℓ, Fin (dd j) → ℂ)) ∈ (lixFullChart dd).source :=
  zero_mem_lixProductChart_source

theorem lixFullChart_zero :
    lixFullChart dd ((0, 0) : ChartSrc × (∀ j : Fin ℓ, Fin (dd j) → ℂ))
      = (0 : Fin (lixRank dd) → ℂ) := by
  show (lixCoordEquiv dd) (lixProductChart dd (0, 0)) = 0
  rw [lixProductChart_zero]
  exact map_zero _

end K1Injectivity.CharClass
