# The cold Ising model in a box with plus boundary (unfinished)

Statement aimed at (`ColdIsingBox/Challenge.lean`): for `d ≥ 3` and low temperature, the Glauber
dynamics of the Ising model in the box of side `L` with plus outside mixes, from the worst start, in
time at most `L^(c b)`. The question goes back to F. Martinelli and F. L. Toninelli
(arXiv:0905.3040). The paper proof is in the research pages
`cold-ising-mixes-fast-in-every-dimension` (and `-proof`) of the main branch.

**The theorem is not yet proved in Lean.** What is proved is the reduction to one missing input.

* **Main theorems.** `ColdIsingBox.plus_boundary_mixing_of_paperInputs` and
  `ColdIsingBox.plus_boundary_mixing_of_hasChain` give the statement under a hypothesis.

The hypothesis `ColdIsing.Mixing.PaperInputs n` (dimension `n + 2`, in
`ColdIsingBox/Mixing/Paper.lean`) has two parts, both statements about equilibria, not about the
dynamics over time: the weak Poincaré inequality for every stage of the descent, whose boundary
condition makes an interface with steps (Proposition 2 of the paper proof), and the closeness of the
equilibria in the box at the resets (Lemma 1). These are the paper's own results, not external
published theorems. Proved in Lean: the chain of stages with its densities, the relaxation of the
stages without interface, the comparison with the true dynamics, and the passage to the worst start.

No `sorry`, no axioms beyond the three standard ones.

AI agents, directed by Sauers, wrote the Lean files and this text. No human expert has checked the
paper proof. Apache 2.0.
