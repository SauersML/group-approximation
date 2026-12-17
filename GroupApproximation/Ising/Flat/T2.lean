import Mathlib
import GroupApproximation.Ising.CylinderHeights
import GroupApproximation.Ising.Flat.FromPaths
import GroupApproximation.Ising.Frame.Region
import GroupApproximation.Ising.MassForm
import GroupApproximation.Ising.Removal
import GroupApproximation.Ising.Spins

/-!
# A flat interface of the cold Ising model in dimension three relaxes in polynomial time

The box has the side `L` and is half filled with each phase: the spins around it are minus below a
level and plus above it.  Then the Glauber dynamics satisfies a weak Poincaré inequality with the
constant `L ^ (c * b)` and an error of at most `L ^ (-60)`, if the inverse temperature `b` is large.
There are no hypotheses left: here the parts of the proof are put together.
-/

set_option autoImplicit false

namespace ColdIsing.Flat

/-- **A flat interface relaxes in polynomial time** at low temperature, in dimension three. -/
theorem t2 : Frame.T2 :=
  flatInterface_of_paths (Spins.spinsAgree 3) (Frame.massForm one_le_two)
    (Frame.cylinderHeights le_rfl) (Frame.removal le_rfl) (TrueLaw.trueLaw one_le_two)
    (Frame.groupsRelax_of_two_le le_rfl) Removal.typicalPaths

end ColdIsing.Flat
