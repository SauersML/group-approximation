---
rg: 2
id: gapped-grid-ground-states-have-small-peps
kind: claim
title: "On an L x L open square grid, the unique ground state of a Hamiltonian with bounded one-site and nearest-neighbour terms and a fixed spectral gap is within 1/L of a projected entangled-pair state of bond dimension polynomial in L (OpenAI)"
---
**ESTABLISHED (literature import)** by `gapped-grid-ground-states-have-small-peps-via-openai`. The theorem is due to
OpenAI, [*Polynomial PEPS approximation of gapped square-grid ground states*](https://github.com/openai/math/tree/main/preprints/Polynomial-PEPS-approximation-of-gapped-square-grid-ground-states-September-24-2026), 24 September 2026.

**In plain words.** The state of many quantum particles on a square grid is described by a number of coefficients that grows exponentially with the number of particles. For the state of lowest energy one hopes for a much shorter description: a small table at each site, glued to the tables of the neighbours. If only neighbours interact, with bounded strength, and the state of lowest energy is unique and separated from all others by a fixed gap, such a description exists up to a small error,
with tables whose size is at most a fixed power of the side length of the grid.

**Statement.** Fix `q >= 2`, `J > 0` and `g > 0`. There are constants `C, c > 0`, depending only on these three numbers, such that the following holds for every `L >= 2`. Put a `q`-dimensional space at each site of the `L x L` square grid with open boundary, and let `H` be a sum of self-adjoint terms of norm at most `J`, one for each site and one for each edge. Suppose that `H` has a unique ground state, given by a unit vector `w`, and that all
other energies are at least `g` above the lowest one. Then there is a nonzero projected entangled-pair state `P` on the same grid, with bond dimension at most `C L^c`, such that `P/||P||` differs from `w`, up to a phase, by at most `1/L` in norm.

Here a projected entangled-pair state of bond dimension `D` is what one gets if one puts on each edge the vector `sum over a <= D of e_a (x) e_a` and applies at each site an arbitrary linear map from the ends of the edges at this site to the space of the site.

**History, as told in the paper.** In one dimension the corresponding theorem is by Hastings. Cirac, Garre-Rubio and Perez-Garcia list the question in dimension two for translation-invariant Hamiltonians on a torus. Huang had such states with a bond dimension that does not depend on `L`, for local measurements only and under an assumption on Renyi entropies. Molnar, Schuch, Verstraete and Cirac had a bond dimension
that is exponential in the square of `log L`, so only a little more than a power of `L`, under an additional assumption on the number of states of low energy. The proof here uses estimates from another paper of OpenAI; see `gapped-ground-states-obey-area-law-in-2d`.

**What it gives us.** No page here depends on it yet. It stands next to `gapped-ground-states-obey-area-law-in-2d`, which bounds the entropy across a cut but gives no description of the state.

**Not said.** The theorem does not say that the tables can be found or used efficiently. It is for the open square, not for the torus of the question in that list, and the constants `C` and `c` are not computed. A stronger conjecture of Schwarz, Buerschaper and Eisert also asks that the approximating state be the ground state of a gapped Hamiltonian of its own; this is not claimed.
