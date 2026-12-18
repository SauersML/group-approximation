/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SlowWalksOnTriangulations.CladoPower
public import SlowWalksOnTriangulations.Statements
public import SlowWalksOnTriangulations.Literal

/-!
# The relaxation time of the cut-and-glue chain on cladograms

The chain is due to David Aldous, "Mixing Times for the Branch-Rotation Chain on Cladograms (or the
Triangulation Walk)", 2003.

For `n ≥ 2` the step `cutAndGlue n` is the matrix `rotation n` (`cutAndGlue_eq_rotation`). So the
bounds for `rotation` hold for `cutAndGlue`: the relaxation time is at least of order
`n ^ (3/2) * log n` (`cutAndGlueSlowerThanThreeHalves`), hence not at most of order `n ^ (3/2)`
(`not_cutAndGlueAtMostThreeHalves`), and profiles give a larger power of `n`
(`cutAndGlueSlowerByAPower_of_profiles`).
-/

@[expose] public section

set_option autoImplicit false

namespace SlowWalksOnTriangulations

open Filter

/-- For `n ≥ 2` the matrix of the step is symmetric and its rows have the sum 1. So
`relaxationTime (cutAndGlue n)` has its usual meaning. -/
theorem isWalk_cutAndGlue {n : ℕ} (hn : 2 ≤ n) : IsWalk (cutAndGlue n) := by
  rw [cutAndGlue_eq_rotation hn]
  exact isWalk_rotation hn

theorem relaxationTime_cutAndGlue :
    ∀ᶠ n : ℕ in atTop, relaxationTime (cutAndGlue n) = relaxationTime (rotation n) := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [cutAndGlue_eq_rotation hn]

/-- **The relaxation time of the cut-and-glue chain is at least of order `n ^ (3/2) * log n`.** -/
theorem cutAndGlueSlowerThanThreeHalves : CutAndGlueSlowerThanThreeHalves := by
  obtain ⟨c, hc, h⟩ := rotationSlowerThanThreeHalves
  refine ⟨c, hc, ?_⟩
  filter_upwards [h, relaxationTime_cutAndGlue] with n h1 h2
  rw [h2]
  exact h1

/-- **The upper bound of order `n ^ (3/2)` does not hold for the cut-and-glue chain.** -/
theorem not_cutAndGlueAtMostThreeHalves : ¬CutAndGlueAtMostThreeHalves :=
  not_atMost_of_slower (τ := fun n => relaxationTime (cutAndGlue n)) cutAndGlueSlowerThanThreeHalves

/-- **Profiles give a relaxation time of order at least `n ^ (3/2 + ε)` for the cut-and-glue
chain.** -/
theorem cutAndGlueSlowerByAPower_of_profiles (h : ProfilesExist) : CutAndGlueSlowerByAPower := by
  obtain ⟨c, ε, hc, hε, h1⟩ := rotationSlowerByAPower_of_profiles h
  refine ⟨c, ε, hc, hε, ?_⟩
  filter_upwards [h1, relaxationTime_cutAndGlue] with n h2 h3
  rw [h3]
  exact h2

end SlowWalksOnTriangulations
