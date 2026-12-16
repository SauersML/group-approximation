---
rg: 2
id: graphs-split-into-pieces-of-low-threshold-citation
kind: route
title: "Citation of OpenAI, Graph Decompositions at the Integral Expectation Threshold, the main theorem"
target: graphs-split-into-pieces-of-low-threshold
requires: []
---

**By citation.** OpenAI, [*Graph Decompositions at the Integral Expectation Threshold*](https://github.com/openai/math/tree/main/preprints/Graph-Decompositions-at-the-Integral-Expectation-Threshold-October-5-2026), 5 October 2026, the main theorem.
PDF at the commit read here (`d8a83e95f278`, 15 December 2026): https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Graph-Decompositions-at-the-Integral-Expectation-Threshold-October-5-2026/graph-threshold-decompositions.pdf

**Statement used.** The main theorem is the target.

**Status of the source (checked 2026-12-16).** Preprint, not refereed. The repository says that its manuscripts were produced by an unnamed internal OpenAI model; it names no human author for this one. A Lean proof in the repository (`lean/docs/175.md`) covers two theorems of the same family: the comparison of fractional and integral expectation thresholds, and Talagrand's conjecture on discrete convexity, which is an input here. The theorem on graphs is not covered. We did not run it.

**What we checked.** The theorem and the parts of the introduction on history and consequences, in the LaTeX source. The proof was not read here.

**Credit, as the paper gives it.** The conjecture is due to R. Ascoli, X. He, J. Park and M. Talagrand, who proved cases with bounded degeneracy. J. Kahn and G. Kalai proposed the comparison of `p_c(H;n)` with `q(H;n)`; J. Park and H. T. Pham proved it with a factor of the order of the logarithm of the number of edges. Here the factor is a constant, but for the pieces and not for `H` itself.
