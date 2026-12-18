/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SlowWalksOnTriangulations.CutAndGlueMain
public import SlowWalksOnTriangulations.Power.Final

/-!
# Both of Aldous's walks are slower than `n ^ (3/2)` by a power of `n`

The two chains and the question are due to David Aldous, "Mixing Times for the Branch-Rotation Chain
on Cladograms (or the Triangulation Walk)", 2003, item 4 of "Some Open Problems".

For some `ε > 0` the relaxation time is at least a constant times `n ^ (3/2 + ε)`, for the flip walk
on the triangulations of the polygon with `n` corners (`slowerByAPower`, in `Power.Final`) and for the
chain on the cladograms with `n` leaves, with the step "cut and glue" that Aldous describes
(`cutAndGlueSlowerByAPower`). `aldousWalksSlowerByAPower` says both in one theorem.
-/

@[expose] public section

set_option autoImplicit false

namespace SlowWalksOnTriangulations

/-- **The relaxation time of the cut-and-glue chain on cladograms is at least of order
`n ^ (3/2 + ε)`, for some `ε > 0`.** -/
theorem cutAndGlueSlowerByAPower : CutAndGlueSlowerByAPower :=
  cutAndGlueSlowerByAPower_of_profiles Power.profilesExist

/-- **For both walks of the problem, the flip walk on triangulations and the cut-and-glue chain on
cladograms, the relaxation time is at least of order `n ^ (3/2 + ε)`, for some `ε > 0`.** -/
theorem aldousWalksSlowerByAPower : SlowerByAPower ∧ CutAndGlueSlowerByAPower :=
  ⟨slowerByAPower, cutAndGlueSlowerByAPower⟩

end SlowWalksOnTriangulations
