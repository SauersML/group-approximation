# Endless loops: random stirring has infinite cycles in every dimension from three on (in work)

Every edge of the grid Z^d carries an independent Poisson clock; when it rings, the two particles at its ends change
places. After time β this gives a random permutation of Z^d. For d ≥ 5 and large β it almost surely has an infinite
cycle (D. Elboim and A. Sly, arXiv:2211.17023). This package is about d ≥ 3.

**In work, and conditional.** The aim is the implication "pin test ⟹ infinite cycles for every d ≥ 3". The pin test, one
inequality about lines that return to a set, is not proved in Lean here and will stand as a visible hypothesis in the
theorem. So this is not a full Lean proof of the theorem for d ≥ 3.

## What it builds on
- `EndlessLoops/Heisenberg/` is taken from the Lean library of [openai/math](https://github.com/openai/math)
  (`lean/OAI/MathematicalPhysics/Heisenberg/`, commit d8a83e95f2784780115951f4e26343f0de305676, Apache License 2.0), the
  formal proof for OpenAI, *Spontaneous magnetization in the quantum Heisenberg ferromagnet* (24 September 2026). Each file
  says what was changed; above all every cycle has weight 1 instead of 2.
- The stirring on Z^d, its lines and its permutation come from [elboim-sly](https://github.com/scottnarmstrong/elboim-sly)
  by Scott Armstrong and Ahmed Bou-Rabee (Apache License 2.0), which this package requires.
- `EndlessLoops/Mesh/` is new: the way from the time mesh in a cube to the Poisson clocks on Z^d.

AI agents, directed by Sauers, wrote the new parts. No human expert has reviewed them.
