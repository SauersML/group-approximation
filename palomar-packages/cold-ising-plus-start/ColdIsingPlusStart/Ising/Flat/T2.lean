/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.CylinderHeights
public import ColdIsingPlusStart.Ising.Flat.FromPaths
public import ColdIsingPlusStart.Ising.Frame.Region
public import ColdIsingPlusStart.Ising.MassForm
public import ColdIsingPlusStart.Ising.Removal
public import ColdIsingPlusStart.Ising.Spins

/-!
# A flat interface of the cold Ising model in dimension three: a weak Poincaré inequality

The box has the base `{1, …, L}^2` and ends at least `C * log L` and at most `2 * L` above and below
the level; the spins around it are minus below the level and plus above it.  If `b` is large, and
`L` is large depending on `b`, the Glauber dynamics satisfies a weak Poincaré inequality with the
constant `L ^ (c * b)` and the error `L ^ (-60)`.  Because of the error this gives fast convergence
only from a start whose density is well below `L ^ 30`.

There are no hypotheses left: here the parts of the proof are put together.

Interfaces are described by walls and groups of walls.  This description is due to R. L. Dobrushin,
Theory Probab. Appl. 17 (1972), 582-600.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.Flat

/-- **A flat interface in dimension three**: at low temperature the Glauber dynamics satisfies a
weak Poincaré inequality whose constant is a power of `L`, with the error `L ^ (-60)`. -/
theorem t2 : Frame.T2 :=
  flatInterface_of_paths (Spins.spinsAgree 3) (Frame.massForm one_le_two)
    (Frame.cylinderHeights le_rfl) (Frame.removal le_rfl) (TrueLaw.trueLaw one_le_two)
    (Frame.groupsRelax_of_two_le le_rfl) Removal.typicalPaths

end ColdIsing.Flat
