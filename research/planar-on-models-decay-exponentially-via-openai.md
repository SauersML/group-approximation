---
rg: 2
id: planar-on-models-decay-exponentially-via-openai
kind: route
title: "OpenAI: exponential decay in two-dimensional classical O(n) models, and mass bounds for O(4)"
target: planar-on-models-decay-exponentially
requires: []
---

**By citation.** OpenAI, [*Exponential decay in two-dimensional classical O(n) models*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Exponential-decay-in-two-dimensional-classical-On-models-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1: "For every integer `n ≥ 3` and every finite `β > 0`, there are constants `A = A(n, β) < ∞` and `m = m(n, β) > 0` such that, for every finite nearest-neighbor square-lattice subgraph `G`, every strength array `b ∈ [0, β]^E`, and all `x, y ∈ V`, `0 ≤ ⟨σ_x · σ_y⟩ ≤ A exp(−m‖x − y‖_2)`."

**Lean.** OpenAI's list of formal proofs names a Lean proof of the theorem for `n >= 3` ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/215.md), statement file `ClassicalON.lean`). We did not run it. The scope page says that the claim on the gap for `n = 4` is not included.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statements of Theorem 1.1 and of Theorem 1.1 and Corollary 1.2 of the paper on `n = 4`, with their definitions, in the papers themselves. The proofs were not read here. Of the third paper only the title and the abstract were read. The second and the third paper are linked on the page of the claim.
