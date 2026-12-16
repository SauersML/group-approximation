---
rg: 2
id: yau-nodal-upper-bound-fails-for-smooth-metrics-via-openai
kind: route
title: "OpenAI: smooth counterexamples to Yau's upper bound for nodal sets from dimension three on, and its proof for surfaces"
target: yau-nodal-upper-bound-fails-for-smooth-metrics
requires: []
---

**By citation.** OpenAI, [*Smooth counterexamples to Yau’s nodal upper bound in dimensions three and four*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Smooth-counterexamples-to-Yaus-nodal-upper-bound-in-dimensions-three-and-four-September-23-2026/paper.pdf), 23 September 2026, Theorems 1.1 and 1.2.

**The theorem in the source.** Theorem 1.1, in words: every neighbourhood of the round metric on `S^3` in the `C^∞` topology contains a smooth metric with nonzero smooth real functions `u_j` and `λ_j → ∞`, `−Δu_j = λ_j u_j`, for which the two-dimensional measure of the zero set of `u_j` divided by `√λ_j` tends to infinity. Theorem 1.2 says the same of one smooth metric on `S^2 × T^2`. "Neither theorem asserts a power-law excess".

**Lean.** OpenAI's list of formal proofs names a Lean proof of Theorems 1.1 and 1.2 ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/350.md), statement file `SmoothYau.lean`). We did not run it. The same scope page names `NodalLength.lean` for the theorem on surfaces and `YauCounterexample.lean` for `S^4 x S^1`; the latter states that the quotient by `√λ` is unbounded, not the excess by a power.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here. The same for the two other papers.
