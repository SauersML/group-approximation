# The cold Ising model in a box with plus boundary (unfinished)

Statement aimed at (`ColdIsingBox/Challenge.lean`): for `d ≥ 3` and low temperature, the Glauber
dynamics of the Ising model in the box of side `L` with plus outside mixes, from the worst start, in
time at most `L^(c b)`. The question goes back to F. Martinelli and F. L. Toninelli
(arXiv:0905.3040). The paper proof is in the research pages
`cold-ising-mixes-fast-in-every-dimension` (and `-proof`) of the main branch.

**The theorem is not yet proved in Lean.** What is proved is the reduction to one missing input.

* **Main theorems.** `ColdIsingBox.plus_boundary_mixing_of_hasChain` is the statement under the
  hypothesis `ColdIsing.Mixing.HasChain d`.

`HasChain d` (in `ColdIsingBox/Mixing/Reduction.lean`) says: there is a chain of polynomially many
stages from a fully frozen one to the box, each step either a warm start with a weak Poincaré
inequality or a redraw of the spins outside the box. It is what sections 1 to 6 of the paper proof
establish for interfaces in a longer box. It is not an external published theorem.

No `sorry` outside the Challenge, no axioms beyond the three standard ones.

AI agents, directed by Sauers, wrote the Lean files and this text. No human expert has checked the
paper proof. Apache 2.0.
