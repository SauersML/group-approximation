---
rg: 2
id: ising-limits-persist-under-weak-interactions-via-openai
kind: route
title: "OpenAI: universality of the planar Ising model under weak finite-range interactions, for interfaces and for bulk correlations"
target: ising-limits-persist-under-weak-interactions
requires: []
---

**By citation.** OpenAI, [*SLE3 universality for weak finite-range Ising interactions*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/SLE3-universality-for-weak-finite-range-Ising-interactions-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1 of the first paper, in words: for `|λ| < λ_0(J, U)` there is a positive `β_c(J, U, λ)`, "independent of domains and boundary data", such that for every bounded Jordan domain `D` with distinct boundary points `a, b` and every uniform approximation of the marked boundary, the rescaled curve at `β_c` "converges in distribution, in the metric (1.2), to chordal SLE_3 in `D` from `a` to `b`. No smoothness of `∂D` is assumed."

**Lean.** OpenAI's list has a page for this group of papers ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/218.md)). Its one statement is a comparison of conditional probabilities on finite graphs from a third paper; neither of the two theorems is there (looked up on 2026-12-16).

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statements of both theorems, with their definitions, in the papers themselves. The second paper is linked on the page of the claim. The proofs were not read here.
