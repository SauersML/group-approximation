---
rg: 2
id: fk-ising-map-spectra-converge-to-liouville
kind: claim
title: "For critical FK-Ising planar maps with n edges the rescaled metric space, n times the eigenvalues of the random walk, and its heat trace at the times n t converge jointly to those of the Liouville quantum sphere with gamma = sqrt(3) (OpenAI)"
---

**ESTABLISHED (literature import)** by `fk-ising-map-spectra-converge-to-liouville-citation`. The result is OpenAI's, not ours.

**The maps.** Choose a rooted planar map `M_n` with `n` edges, loops and multiple edges allowed, together with a set `A` of its edges, with probability proportional to `2^(l/2)`, where `l = 2 k(A) + |A| - |V|`, `V` is the set of vertices and `k(A)` is the number of components of the graph `(V, A)`. Let `d_n` be the graph distance on `V`, and let `m_n` give a vertex the mass (degree)/(2n). The walk waits an exponential time of mean one, then moves along a uniformly chosen half-edge at its place. Let `0 = a_0 <= a_1 <= ...` be the eigenvalues of minus its generator, with `a_j = infinity` for `j >= |V|`.

**The limit.** Let `h` be the Liouville quantum sphere of area one with `gamma = sqrt(3)`, with area measure `m_h` and metric `D_h`. The form `(1/2)` times the Dirichlet integral on the round sphere, closed on `L^2(m_h)`, has a self-adjoint operator with discrete eigenvalues `0 = b_0 <= b_1 <= ...`, whose kernel are the constants; it belongs to Liouville Brownian motion.

**Theorem.** There are constants `c_n`, not random and defined by the laws of the diameters of the maps and of the limit, such that, as `n` tends to infinity,

    ( (V, c_n d_n, m_n),  (n a_j)_(j >= 0),  t -> sum exp(-n t a_j) )

converges jointly in law to `( (sphere, D_h, m_h), (b_j)_(j >= 0), t -> sum exp(-t b_j) )`. The first entry converges in the Gromov-Hausdorff-Prokhorov sense, the second for finitely many `j` at a time, the third uniformly for `t` in compact subsets of `(0, infinity)`.

**Walks.** Two more papers:

- [*Random Walks on Critical FK-Ising Maps and Liouville Brownian Motion*](https://github.com/openai/math/tree/main/preprints/Random-Walks-on-Critical-FK-Ising-Maps-and-Liouville-Brownian-Motion-October-5-2026), 5 October 2026: on the same maps, any fixed number of independent simple random walks started from `m_n`, run at speed `n`, converge jointly with the metric space to independent Liouville Brownian motions started from `m_h`.
- [*A Linear Clock for Random Walk on Tree-Weighted Planar Maps*](https://github.com/openai/math/tree/main/preprints/A-Linear-Clock-for-Random-Walk-on-Tree-Weighted-Planar-Maps-October-5-2026), 5 October 2026: for maps weighted by their number of spanning trees, with `gamma = sqrt(2)`, the conditional law of the walk at speed `n`, given the map and its tree, converges together with the metric space to the conditional law of Liouville Brownian motion, given `h`.

**What it does not say.** The walks start from the stationary measure; other starting points are not claimed in the paper on FK-Ising maps.

Source: OpenAI, *Spectral convergence for critical FK-Ising planar maps*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/Spectral-convergence-for-critical-FK-Ising-planar-maps-October-5-2026
