---
rg: 2
id: euclidean-ramsey-sets-are-classified-via-openai
kind: route
title: "OpenAI: the tensor criterion for finite Euclidean Ramsey sets, and Corollary 7.2 on transitive sets"
target: euclidean-ramsey-sets-are-classified
requires: []
---

**By citation.** OpenAI, [*A classification of finite Euclidean Ramsey configurations*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-classification-of-finite-Euclidean-Ramsey-configurations-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1 and Corollary 7.2.

**The theorem in the source.** Theorem 1.1: "Then `A` is Ramsey if and only if there is a matrix `P ∈ Mat_{d+1}(B)` such that `(p_i ⊗ 1)^T P (1 ⊗ p_i) = 0` (`1 ≤ i ≤ s`), `m_F(P_{αβ}) = δ_{αβ}` (`1 ≤ α, β ≤ d`)." Here `B = F ⊗_Q F`. Corollary 7.2: "Every nonempty subset of a finite transitive Euclidean set is Ramsey."

**Lean.** OpenAI's list of formal proofs names a Lean proof of the classification ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/172.md), statement file `EuclideanRamsey.lean`). We did not run it. It names another one for subsets of transitive sets (`EuclideanRamseyTransitive.lean`).

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
