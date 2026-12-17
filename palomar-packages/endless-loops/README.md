# Endless loops: two halves of an argument about random stirring in dimension three and higher (in work)

Every edge of the grid Z^d carries an independent Poisson clock of rate one; when it rings, the two particles at its ends
change places. After time β this gives a random permutation of Z^d. For d ≥ 5 and large β it almost surely has an infinite
cycle (D. Elboim and A. Sly, arXiv:2211.17023). This package is about d ≥ 3.

**This is not a Lean proof that infinite cycles exist for d ≥ 3.** The package is in work and has two halves:

1. **Up to the estimate for returns.** In a finite cube with a discrete time, a bound for all problems with more pins gives a
   bound for the mean share of returns (`mesh_return_step`, `cube_return_step`). Beside it stands a general induction over
   finite sets for two abstract functions (`finite_pin_induction`).
2. **From cubes to Z^d.** If for large β the line of the origin stays inside the cube with probability at most p < 1, for
   every size of the cube and on every fine mesh of times (`MeshBound` in `EndlessLoops/Mesh/Statements.lean`), then the stirring on Z^d almost surely has an
   infinite cycle (`infiniteCycles_of_meshBound`). Here `MeshBound` is a hypothesis.

The link between the two halves is on paper only. It needs an inequality called the pin test, which is neither stated nor
proved in Lean here, and the step that puts the pieces of the first half together with it. So `MeshBound` isn't proved in
Lean either.

## What it builds on
- `EndlessLoops/Heisenberg/` is taken from the Lean library of [openai/math](https://github.com/openai/math)
  (`lean/OAI/MathematicalPhysics/Heisenberg/`, commit d8a83e95f2784780115951f4e26343f0de305676, Apache License 2.0), the
  formal proof for OpenAI, *Spontaneous magnetization in the quantum Heisenberg ferromagnet* (24 September 2026). Each file
  says what was changed; above all every cycle has weight 1 instead of 2.
- The stirring on Z^d, its lines and its permutation come from [elboim-sly](https://github.com/scottnarmstrong/elboim-sly)
  by Scott Armstrong and Ahmed Bou-Rabee (Apache License 2.0), which this package requires.
- `EndlessLoops/Mesh/` is new: the way from the time mesh in a cube to the Poisson clocks on Z^d.

AI agents, directed by Sauers, wrote the new parts. No human expert has reviewed them, nor the
proof on paper.
