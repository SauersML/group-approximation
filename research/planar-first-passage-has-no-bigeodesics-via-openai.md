---
rg: 2
id: planar-first-passage-has-no-bigeodesics-via-openai
kind: route
title: "OpenAI: no bigeodesics in planar first-passage percolation"
target: planar-first-passage-has-no-bigeodesics
requires: []
---

**By citation.** OpenAI, [*No bigeodesics in planar first-passage percolation*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/No-bigeodesics-in-planar-first-passage-percolation-September-24-2026/main.pdf), 24 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1, in words: let `G` have no atoms and `E[min{X_1, X_2, X_3, X_4}^2] < ∞` for independent `X_i` with law `G`. "Then, with probability one, there is no sequence `(v_i)_{i∈Z}` of pairwise distinct vertices with consecutive vertices adjacent and" the sum of the edge weights from `v_i` to `v_j` equal to `T(v_i, v_j)` "for every `i < j`."

**Lean.** OpenAI's list has a page of formal proofs on planar first-passage percolation ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/212.md)). Its two statements are about the limit shape for Gamma weights, not about bigeodesics (looked up on 2026-12-16).

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
