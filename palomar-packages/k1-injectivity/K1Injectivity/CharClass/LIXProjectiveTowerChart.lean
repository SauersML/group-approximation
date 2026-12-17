/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LIXProjectiveBaseChart

/-! # The projective factor as a partial homeomorphism, over the tower -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace K1Injectivity.CharClass

open Set
open K1Injectivity.STW59

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {dd : Fin ℓ → ℕ}

/-! ## 1. One factor -/

theorem continuousOn_chartInv (d : ℕ) :
    ContinuousOn (CPn.chartInv (d := d)) (CPn.chartSet d) :=
  continuousOn_iff_continuous_domRestrict.mpr CPn.continuous_chartInv_on

/-! ## 2. The tower -/

/-- The target of the tower chart: every coordinate in its own chart domain. -/
def cpTowerTarget (dd : Fin ℓ → ℕ) : Set (baseY dd) :=
  pi univ fun j => CPn.chartSet (dd j)

theorem isOpen_cpTowerTarget : IsOpen (cpTowerTarget dd) :=
  isOpen_set_pi finite_univ fun _ _ => CPn.isOpen_chartSet

/-- **The projective directions of the base chart, as a partial homeomorphism.** -/
def cpTowerChart (dd : Fin ℓ → ℕ) :
    OpenPartialHomeomorph (∀ j : Fin ℓ, Fin (dd j) → ℂ) (baseY dd) where
  toFun := cpBaseChartFun dd
  invFun := fun y j => CPn.chartInv (y j)
  source := univ
  target := cpTowerTarget dd
  map_source' := by
    intro z _ j _
    exact CPn.chartAt_mem_chartSet (z j)
  map_target' := fun _ _ => mem_univ _
  left_inv' := by
    intro z _
    funext j
    exact CPn.chartInv_chartAt (z j)
  right_inv' := by
    intro y hy
    funext j
    exact CPn.chartAt_chartInv (y j) (hy j (mem_univ j))
  open_source := isOpen_univ
  open_target := isOpen_cpTowerTarget
  continuousOn_toFun := continuous_cpBaseChartFun.continuousOn
  continuousOn_invFun := by
    refine continuousOn_pi.mpr fun j => ?_
    refine (continuousOn_chartInv (dd j)).comp (continuousOn_apply j _) ?_
    intro y hy
    exact hy j (mem_univ j)

end K1Injectivity.CharClass
