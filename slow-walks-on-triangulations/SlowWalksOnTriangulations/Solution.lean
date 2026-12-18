/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SlowWalksOnTriangulations.Defs
import SlowWalksOnTriangulations.PowerMain

/-!
# Both walks are slower than `n ^ (3/2)` by a power of `n`

The two theorems of `Challenge.lean`, with the same definitions (`Defs.lean`) and the same statements.
They are `slowerByAPower` for the triangulation walk and `cutAndGlueSlowerByAPower` for the
branch-rotation chain on cladograms, with the inequalities written out.
-/

@[expose] public section

set_option autoImplicit false

namespace SlowWalksOnTriangulations

open Finset Filter

/-- **The triangulation walk is slower than `n ^ (3/2)` by a power of `n`.** There are `c > 0` and
`ε > 0` such that for all large `n` the walk on the triangulations of the polygon with `n` corners has a
relaxation time of at least `c * n ^ (3/2 + ε)`. So its relaxation time is not at most of order
`n ^ (3/2)`, and not at most of order `n ^ (3/2)` times a power of `log n` either. -/
theorem triangulation_walk_slower_by_a_power :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ (3 / 2 + ε : ℝ) ≤ relaxationTime (walk n) :=
  slowerByAPower

/-- **The branch-rotation chain is slower than `n ^ (3/2)` by a power of `n`.** There are `c > 0` and
`ε > 0` such that for all large `n` the chain on the cladograms with `n` leaves has a relaxation time of
at least `c * n ^ (3/2 + ε)`. So its relaxation time is not at most of order `n ^ (3/2)`, and not at
most of order `n ^ (3/2)` times a power of `log n` either. -/
theorem branch_rotation_chain_slower_by_a_power :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ (3 / 2 + ε : ℝ) ≤ relaxationTime (cutAndGlue n) :=
  cutAndGlueSlowerByAPower

end SlowWalksOnTriangulations
