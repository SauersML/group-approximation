---
rg: 2
id: kadison-ringrose-cohomology-conjecture-holds-via-openai
kind: route
title: "OpenAI: every bounded cocycle of degree at least two on a von Neumann algebra has a bounded primitive"
target: kadison-ringrose-cohomology-conjecture-holds
requires: []
---

**By citation.** OpenAI, [*Vanishing of higher bounded Hochschild cohomology*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Vanishing-of-higher-bounded-Hochschild-cohomology-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1: "Let `M` be a complex von Neumann algebra and let `k ≥ 2`. Every `f ∈ C^k_b(M, M)` satisfying `df = 0` has the form `f = dg` for some `g ∈ C^{k-1}_b(M, M)`. Consequently `H^k_b(M, M) = 0`."

**Why this is the target.** The theorem covers `k >= 2`. For `k = 1` the source quotes the theorem of Kadison and Sakai, which is the degree-one part of the target.

**Lean.** OpenAI's list of formal proofs names a Lean proof of the degrees `k >= 2` ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/295.md), statement file `KadisonRingrose.lean`). We did not run it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
