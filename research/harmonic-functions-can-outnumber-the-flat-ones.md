---
rg: 2
id: harmonic-functions-can-outnumber-the-flat-ones
kind: claim
title: "Some complete manifolds with nonnegative Ricci curvature have more harmonic functions of integer growth k than flat space of the same dimension (OpenAI)"
---
**ESTABLISHED (literature import)** by `harmonic-functions-outnumber-flat-ones-via-openai`. The theorem is due to
OpenAI, [*A counterexample to integer-degree harmonic dimension comparison*](https://github.com/openai/math/tree/main/preprints/A-counterexample-to-integer-degree-harmonic-dimension-comparison-September-25-2026), 25 September 2026.

The second part is in OpenAI, [*A Three-Dimensional Counterexample to Integer-Degree Harmonic Dimension Comparison*](https://github.com/openai/math/tree/main/preprints/A-Three-Dimensional-Counterexample-to-Integer-Degree-Harmonic-Dimension-Comparison-September-26-2026), 26 September 2026.

**In plain words.** Harmonic functions describe temperatures that no longer change. On flat space, those that grow at most like the `k`-th power of the distance are polynomials, and one can count how many of them are independent of each other. It was asked whether curving the space in the "positive" sense can only make their number smaller. It can make it larger.

**Statement.** For a complete connected Riemannian manifold `M` let `h_k(M)` be the dimension of the space of harmonic functions `u` with `|u(x)| <= C (1 + dist(o, x))^k` for some `C`, where `o` is a fixed point.
1. There are an even `n >= 8`, an integer `k >= 2` and a complete smooth metric on `R^n` with nonnegative Ricci curvature such that `h_k` is larger than for the flat metric. One can take `n = 16` and `k = 50000`.
2. Let `4/9 < v < 1` and `1 < c < 9v/4`. For every large integer `k` there is a complete smooth metric on `R^3` with nonnegative Ricci curvature and `h_k >= c (k + 1)^2`; for the flat metric `h_k = (k + 1)^2`. The volume of its large balls is asymptotically `v` times the flat one.

**History, as told in the papers.** The question is Yau's. For `k = 1` the number is at most that of flat space, by Li and Tam. Colding and Minicozzi proved that the spaces are finite-dimensional, with bounds of the right order in `k`. Donnelly had examples in dimension at least five with too many harmonic functions for some growth between one and two that is not an integer. If the manifold looks like one single cone from far away and its balls grow as fast as possible, a theorem of Huang bounds the number by the spectrum of the cone; the new examples have several such cones. The bound of flat space does hold with more
hypotheses: for locally conformally flat metrics (Cai and Lai), and in dimension three for nonnegative sectional curvature and positive asymptotic volume (Lin, Wang and Xu).

**What it gives us.** No page here depends on it yet.

**Not said.** In part 2 the metric is chosen after `k` and may depend on it. No single manifold is given on which the number is too large for infinitely many `k`.
