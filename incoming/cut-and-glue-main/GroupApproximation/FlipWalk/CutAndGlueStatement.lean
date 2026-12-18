import GroupApproximation.FlipWalk.LiteralStatement

/-!
# The relaxation time of the cut-and-glue chain on cladograms: the statements

David Aldous ("Mixing Times for the Branch-Rotation Chain on Cladograms (or the Triangulation Walk)",
item 4 of "Some Open Problems", May 2003) asks for an upper bound of order `n ^ (3/2)` for the
relaxation time of two chains. This file is about the one on cladograms, for the step
`cutAndGlue` that he describes: cut an edge, and glue the part that was cut off to an edge next to
the place where it was.

`CutAndGlueSlowerThanThreeHalves`: the relaxation time is at least a constant times
`n ^ (3/2) * log n`. `CutAndGlueSlowerByAPower`: it is at least a constant times `n ^ (3/2 + ε)`, for
some `ε > 0`; this is stronger. By each of them the upper bound asked for
(`CutAndGlueAtMostThreeHalves`) does not hold for this chain.

This file has only the statements, no proofs of them.
-/

set_option autoImplicit false

namespace GroupApproximation.FlipWalk

open Filter

/-- For all large `n` the cut-and-glue chain on the cladograms with `n` leaves has a relaxation time
of at least `c * n ^ (3/2) * log n`. -/
def CutAndGlueSlowerThanThreeHalves : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    c * (n : ℝ) ^ (3 / 2 : ℝ) * Real.log n ≤ relaxationTime (cutAndGlue n)

/-- There are `c > 0` and `ε > 0` such that for all large `n` the cut-and-glue chain on the
cladograms with `n` leaves has a relaxation time of at least `c * n ^ (3/2 + ε)`. -/
def CutAndGlueSlowerByAPower : Prop :=
  ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
    c * (n : ℝ) ^ (3 / 2 + ε : ℝ) ≤ relaxationTime (cutAndGlue n)

/-- The upper bound that the problem asks for, for this chain: the relaxation time is at most of order
`n ^ (3/2)`. -/
def CutAndGlueAtMostThreeHalves : Prop :=
  ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, relaxationTime (cutAndGlue n) ≤ C * (n : ℝ) ^ (3 / 2 : ℝ)

end GroupApproximation.FlipWalk
