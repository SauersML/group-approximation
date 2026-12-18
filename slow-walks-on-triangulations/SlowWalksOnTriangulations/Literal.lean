/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SlowWalksOnTriangulations.LiteralCount
public import SlowWalksOnTriangulations.CladoMain

/-!
# The cut-and-glue step is the matrix `rotation`

The chain is due to David Aldous, "Mixing Times for the Branch-Rotation Chain on Cladograms (or the
Triangulation Walk)", 2003.

`cutAndGlue n` is one step of the chain as Aldous describes it, and `rotation n` is the matrix in
which each exchange of one cluster has the probability `3 / (8 (n - 1))`. They are equal for `n ≥ 2`
(`cutAndGlue_eq_rotation`). For `n = 0` and `n = 1` there is no edge that can be cut.
-/

@[expose] public section

set_option autoImplicit false

namespace SlowWalksOnTriangulations

open Finset

variable {n : ℕ}

/-- **The cut-and-glue step is the matrix `rotation`.** -/
theorem cutAndGlue_eq_rotation (hn : 2 ≤ n) : cutAndGlue n = rotation n := by
  have off : ∀ T T' : Cladogram n, T ≠ T' → cutAndGlue n T T' = rotation n T T' := by
    intro T T' hne
    by_cases hE : IsExchange T T'
    · rw [cutAndGlue_of_exchange hne hE, rotation_of_exchange hE, rate]
    · rw [cutAndGlue_of_not hne hE, rotation_of_not hne hE]
  ext T T'
  by_cases h : T = T'
  · rw [← h]
    have h1 := (add_sum_erase univ (cutAndGlue n T) (mem_univ T)).trans
      (cutAndGlue_row_sum hn T)
    have h2 := (add_sum_erase univ (rotation n T) (mem_univ T)).trans
      ((isWalk_rotation hn).row_sum T)
    have h3 : ∑ U ∈ univ.erase T, cutAndGlue n T U = ∑ U ∈ univ.erase T, rotation n T U :=
      sum_congr rfl fun U hU => off T U (Ne.symm (ne_of_mem_erase hU))
    linarith
  · exact off T T' h

/-- No entry of `rotation` is negative, not even on the diagonal: they are the probabilities of the
step. -/
theorem rotation_nonneg (hn : 2 ≤ n) (T T' : Cladogram n) : 0 ≤ rotation n T T' := by
  rw [← cutAndGlue_eq_rotation hn]
  exact cutAndGlue_nonneg hn T T'

end SlowWalksOnTriangulations
