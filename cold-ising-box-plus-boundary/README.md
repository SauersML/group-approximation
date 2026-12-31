# The cold Ising model in a box with plus boundary (unfinished)

Statement aimed at (`ColdIsingBox/Challenge.lean`): for `d ≥ 3` and low temperature, the Glauber
dynamics of the Ising model in the box of side `L` with plus outside mixes, from the worst start, in
time at most `L^(c b)`. The question goes back to F. Martinelli and F. L. Toninelli
(arXiv:0905.3040). The paper proof is in the research pages
`cold-ising-mixes-fast-in-every-dimension` (and `-proof`) of the main branch.

**The theorem is not yet proved in Lean.** What is proved is the statement under hypotheses.

* **Main theorems.** `ColdIsingBox.plus_boundary_mixing_three_of_stair`,
  `ColdIsingBox.plus_boundary_mixing_three_of_halfStep`,
  `ColdIsingBox.plus_boundary_mixing_three_of_step`,
  `ColdIsingBox.plus_boundary_mixing_three_of_descent` (dimension three) and
  `ColdIsingBox.plus_boundary_mixing_of_coreInputs` (every dimension) give the statement under a
  hypothesis.

In dimension three the only hypothesis is `ColdIsing.Stepped.StairRelaxes`: the weak Poincare
inequality in the box whose ground state is a staircase (the part of Proposition 2 of the paper
proof that concerns a step, after the symmetry of the box). The stages with a flat boundary condition are proved, from the
weak Poincare inequality for a flat interface of the package `cold-ising-plus-start`. In higher
dimensions `ColdIsing.Mixing.CoreInputs n` asks for all stages of the descent, and in addition that
the equilibria almost agree in the box at the *wrapped* resets, where the level of the boundary
condition changes in a coordinate other than the last one. These are the paper's own results, not
external published theorems.

Proved in Lean: the chain of stages with its densities, the relaxation of the stages without
interface, the other resets (from all minus, to all plus, and from each level to the next), the
comparison with the true dynamics, and the passage to the worst start. The resets use the rigidity
of the flat interface (R. L. Dobrushin), proved in the files copied from `cold-ising-plus-start`,
and a barrier argument (`Mixing/Barrier.lean`).

No `sorry`, no axioms beyond the three standard ones.

AI agents, directed by Sauers, wrote the Lean files and this text. No human expert has checked the
paper proof. Apache 2.0.
