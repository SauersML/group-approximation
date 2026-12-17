import EndlessLoops.Mesh.CoinLaw
import EndlessLoops.Mesh.Conclusion
import EndlessLoops.Mesh.Lines
import EndlessLoops.Mesh.Paths
import EndlessLoops.Mesh.Rounds
import EndlessLoops.Mesh.Sweep

/-!
# From the estimate in cubes to infinite cycles

Every edge of the grid carries a Poisson clock of rate one, and when it rings, the two particles at its
ends change places. If for large `β` the line of the origin stays inside a finite cube with
probability at most `p < 1`, for every size of the cube and on every fine mesh of times, then the
permutation after the time `β` almost surely has an infinite cycle.

The estimate in cubes, `MeshBound`, is a hypothesis and is NOT proved in this package. The definitions
of the stirring and of its infinite cycles are those of Armstrong and Bou-Rabee (`elboim-sly`), and
the conclusion is that of their theorem `ElboimSly.root_R2`.
-/

namespace EndlessLoops

universe u

/-- **Infinite cycles from the estimate in the cube.** If `MeshBound` holds in the dimension `d+1`,
then for all large `β` the random stirring on `ℤ^(d+1)` almost surely has an infinite cycle. -/
theorem infiniteCycles_of_meshBound (d : ℕ) (h : MeshBound d) : InfiniteCycles.{u} (d+1) :=
  infiniteCycles d (finiteCycleBound d h (coinLaw d) (directedClocks d)
    (linesOnTheMesh d (oneRingPerRound d) (roundOnTheMesh d) (pathInARound (d+1))))

end EndlessLoops
