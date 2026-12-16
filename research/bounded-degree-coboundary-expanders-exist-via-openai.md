---
rg: 2
id: bounded-degree-coboundary-expanders-exist-via-openai
kind: route
title: "OpenAI: bounded-degree coboundary expanders over F_2 in all dimensions"
target: bounded-degree-coboundary-expanders-exist
requires: []
---

**By citation.** OpenAI, [*Bounded-degree coboundary expanders in every dimension*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Bounded-degree-coboundary-expanders-in-every-dimension-September-24-2026/paper.pdf), 24 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1: "For every integer `d ≥ 3`, there exist constants `D < ∞`, `ε > 0`, and finite connected pure `d`-dimensional simplicial complexes `X_m`, with `|X_m(0)| → ∞`, such that every vertex belongs to at most `D` faces of dimension `d` and, for every `f ∈ C^i(X_m; F_2)`, `‖δ_i f‖ ≥ ε dist(f, B^i(X_m))` (`0 ≤ i < d`). The constants are independent of `m`, `i`, and `f`."

**Lean.** OpenAI's list of formal proofs names a Lean proof of this theorem ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/177.md), statement file `CoboundaryExpanders.lean`). We did not run it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
