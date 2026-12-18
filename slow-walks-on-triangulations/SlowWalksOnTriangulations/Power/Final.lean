/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SlowWalksOnTriangulations.CladoPower
public import SlowWalksOnTriangulations.Power
public import SlowWalksOnTriangulations.Power.Profiles

/-!
# Two walks that are slower than `n ^ (3/2)` by a power of `n`

For some `ε > 0` the relaxation time of the flip walk on the triangulations of the polygon with `n`
corners is at least a constant times `n ^ (3/2 + ε)` (`slowerByAPower`), and so is the relaxation time
of the branch-rotation chain on the cladograms with `n` leaves (`rotationSlowerByAPower`).

Both follow from the same functions of binary trees (`Power.profilesExist`).
-/

@[expose] public section

set_option autoImplicit false

namespace SlowWalksOnTriangulations

/-- **The relaxation time of the flip walk on triangulations is at least of order `n ^ (3/2 + ε)`, for
some `ε > 0`.** -/
theorem slowerByAPower : SlowerByAPower :=
  slowerByAPower_of_profiles Power.profilesExist

/-- **The relaxation time of the branch-rotation chain on cladograms is at least of order
`n ^ (3/2 + ε)`, for some `ε > 0`.** -/
theorem rotationSlowerByAPower : RotationSlowerByAPower :=
  rotationSlowerByAPower_of_profiles Power.profilesExist

end SlowWalksOnTriangulations
