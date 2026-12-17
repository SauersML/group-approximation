/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LIXChartIso

/-! # A contractible neighbourhood of the zero, inside any prescribed open set -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace K1Injectivity.CharClass

open Set Metric
open K1Injectivity.STW59

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {dd : Fin ℓ → ℕ}

/-! ## 1. A ball whose image lands in `U` -/

theorem exists_ball_image_subset (dd : Fin ℓ → ℕ)
    (U : Set (↥sphereOne × baseM dd)) (hU : IsOpen U) (hzU : lixZero dd ∈ U) :
    ∃ ε > 0, ball (0 : ChartSrc × (∀ j : Fin ℓ, Fin (dd j) → ℂ)) ε ⊆
      (lixBC dd).source ∩ (lixBC dd) ⁻¹' U := by
  refine Metric.isOpen_iff.mp ?_ _ ⟨zero_mem_lixBC_source, ?_⟩
  · exact (lixBC dd).continuousOn.isOpen_inter_preimage (lixBC dd).open_source hU
  · show lixBC dd ((0, 0) : ChartSrc × (∀ j : Fin ℓ, Fin (dd j) → ℂ)) ∈ U
    rw [lixBC_zero]
    exact hzU

/-- The radius of a ball whose chart image lies inside `U`. -/
def lixBaseEps (dd : Fin ℓ → ℕ) (U : Set (↥sphereOne × baseM dd)) (hU : IsOpen U)
    (hzU : lixZero dd ∈ U) : ℝ :=
  (exists_ball_image_subset dd U hU hzU).choose

theorem lixBaseEps_pos (U : Set (↥sphereOne × baseM dd)) (hU : IsOpen U)
    (hzU : lixZero dd ∈ U) : 0 < lixBaseEps dd U hU hzU :=
  (exists_ball_image_subset dd U hU hzU).choose_spec.1

theorem lixBaseBallPre_subset (U : Set (↥sphereOne × baseM dd)) (hU : IsOpen U)
    (hzU : lixZero dd ∈ U) :
    ball (0 : ChartSrc × (∀ j : Fin ℓ, Fin (dd j) → ℂ)) (lixBaseEps dd U hU hzU) ⊆
      (lixBC dd).source ∩ (lixBC dd) ⁻¹' U :=
  (exists_ball_image_subset dd U hU hzU).choose_spec.2

/-! ## 2. The neighbourhood in the base -/

/-- **A contractible open neighbourhood of the section's zero, inside `U`.** -/
def lixBaseBall (dd : Fin ℓ → ℕ) (U : Set (↥sphereOne × baseM dd)) (hU : IsOpen U)
    (hzU : lixZero dd ∈ U) : Set (↥sphereOne × baseM dd) :=
  (lixBC dd) '' ball 0 (lixBaseEps dd U hU hzU)

theorem lixBaseBall_subset (U : Set (↥sphereOne × baseM dd)) (hU : IsOpen U)
    (hzU : lixZero dd ∈ U) : lixBaseBall dd U hU hzU ⊆ U := by
  rintro _ ⟨w, hw, rfl⟩
  exact (lixBaseBallPre_subset U hU hzU hw).2

theorem lixZero_mem_lixBaseBall (U : Set (↥sphereOne × baseM dd)) (hU : IsOpen U)
    (hzU : lixZero dd ∈ U) : lixZero dd ∈ lixBaseBall dd U hU hzU :=
  ⟨(0, 0), mem_ball_self (lixBaseEps_pos U hU hzU), lixBC_zero⟩

/-! ## 3. Contractibility -/

/-- The chart, cut down to the ball: its source **is** the ball and its target **is** the
neighbourhood, so it is the homeomorphism that transports contractibility. -/
def lixBallChart (dd : Fin ℓ → ℕ) (U : Set (↥sphereOne × baseM dd)) (hU : IsOpen U)
    (hzU : lixZero dd ∈ U) :
    OpenPartialHomeomorph (ChartSrc × (∀ j : Fin ℓ, Fin (dd j) → ℂ))
      (↥sphereOne × baseM dd) :=
  (lixBC dd).restrOpen (ball 0 (lixBaseEps dd U hU hzU)) isOpen_ball

theorem lixBallChart_source (U : Set (↥sphereOne × baseM dd)) (hU : IsOpen U)
    (hzU : lixZero dd ∈ U) :
    (lixBallChart dd U hU hzU).source
      = ball (0 : ChartSrc × (∀ j : Fin ℓ, Fin (dd j) → ℂ)) (lixBaseEps dd U hU hzU) := by
  rw [lixBallChart, OpenPartialHomeomorph.restrOpen_source]
  exact inter_eq_right.mpr fun _ hw => (lixBaseBallPre_subset U hU hzU hw).1

/-- **The neighbourhood is contractible**, being homeomorphic to a ball. -/
theorem contractibleSpace_lixBallChart_target (U : Set (↥sphereOne × baseM dd))
    (hU : IsOpen U) (hzU : lixZero dd ∈ U) :
    ContractibleSpace ↥(lixBallChart dd U hU hzU).target := by
  have : ContractibleSpace
      ↥(ball (0 : ChartSrc × (∀ j : Fin ℓ, Fin (dd j) → ℂ)) (lixBaseEps dd U hU hzU)) :=
    (convex_ball _ _).contractibleSpace ⟨_, mem_ball_self (lixBaseEps_pos U hU hzU)⟩
  have : ContractibleSpace ↥(lixBallChart dd U hU hzU).source :=
    (Homeomorph.setCongr (lixBallChart_source U hU hzU)).contractibleSpace
  exact (lixBallChart dd U hU hzU).toHomeomorphSourceTarget.symm.contractibleSpace

end K1Injectivity.CharClass
