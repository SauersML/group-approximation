---
rg: 2
id: qaoa-reaches-the-sk-ground-state-energy
kind: claim
title: "For the Sherrington-Kirkpatrick model without external field the expected energy per spin that the quantum approximate optimization algorithm reaches with the best angles, first with infinitely many spins and then with growing depth, tends to the optimum (OpenAI)"
---
**ESTABLISHED (literature import)** by `qaoa-reaches-the-sk-ground-state-energy-via-openai`. The theorem is due to
OpenAI, [*QAOA attains the SK ground-state energy in the thermodynamic-first limit*](https://github.com/openai/math/tree/main/preprints/QAOA-attains-the-SK-ground-state-energy-in-the-thermodynamic-first-limit-September-25-2026), 25 September 2026.

**In plain words.** This quantum algorithm (QAOA for short) looks for good solutions of an optimization problem by alternating two simple operations a fixed number of times. The number of rounds is called the depth. For a standard model with random couplings it was conjectured that, with enough rounds, the algorithm comes on average as close as one likes to the best possible energy of very large problems, where the number of rounds depends only on the accuracy
and not on the size of the problem. This is true in the limit of infinitely many spins.

**Statement.** Let `J_ij`, `i < j <= n`, be independent standard Gaussian variables and `h(s) = n^(-1/2) sum over i < j of J_ij s_i s_j` for `s` in `{-1, 1}^n`. Let `P` be the limit of `1/n` times the expected maximum of `h`. For a depth `p` and real angles `a, b` in `R^p` let `v_p(a, b)` be the limit, for `n` to infinity, of the expected energy per spin of the state that the algorithm makes from the uniform superposition with these angles, the cost operator
`h` and the usual mixer (the sum of the Pauli `X`). Then the supremum of `v_p` over all angles tends to `P` for `p` to infinity. So for every `e > 0` there are a depth and fixed angles, independent of `n` and of the `J_ij`, with `v_p(a, b) >= P - e`.

The paper derives a result on cuts of regular graphs (Corollary 1.2). For every `e > 0` there are a depth, fixed angles and a `D_0` such that in every graph of degree `D + 1`, `D >= D_0`, and large enough girth the algorithm, with one set of angles divided by `sqrt(D)`, cuts on average at least the share `1/2 + (P - e)/sqrt(D)` of the edges. In random regular graphs this is, with probability tending to one, the best possible up to `e/sqrt(D)`, if first the number of vertices and then the degree tends to infinity. For all graphs of large girth the paper does not claim that.

**History, as told in the paper.** The algorithm is by Farhi, Goldstone and Gutmann. Together with Zhou they computed its performance on this model for each fixed depth. Basso, Farhi, Marwaha, Villalonga and Zhou conjectured the theorem. Boulebnane and coauthors, and Sels and Morone, had numerical evidence. For a fixed problem and growing depth, convergence to the optimum was known from the start; that is a different order of limits. For classical algorithms Montanari had the
corresponding result under an assumption on the Parisi measure at positive temperature, which Lopatto has since proved (preprint of 2026). The theorem at temperature zero that the first route of the proof takes from another paper of OpenAI is, by the paper, also in a preprint of Chen of 2026.

**What it gives us.** No page here depends on it yet.

**Not said.** There is no bound on the depth that a given accuracy needs, no efficient way to find the angles, and no statement for a fixed finite `n`. The theorem does not say that the algorithm is better than classical ones.
