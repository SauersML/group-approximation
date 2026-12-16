---
rg: 2
id: vertex-cover-is-np-hard-below-factor-two-via-openai
kind: route
title: "OpenAI: a reduction from 3-SAT with vertex covers of relative size below 1/2 + 1/m or above 1 - 1/m"
target: vertex-cover-is-np-hard-below-factor-two
requires: []
---

**By citation.** OpenAI, [*The Factor-Two Hardness Threshold for Vertex Cover*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Factor-Two-Hardness-Threshold-for-Vertex-Cover-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1 and Corollary 1.2.

**The theorem in the source.** Theorem 1.1: "For every fixed integer `m ≥ 4`, there is a deterministic polynomial-time reduction from 3SAT to finite simple undirected unweighted graphs with the following guarantees: the formula is satisfiable ⟹ `τ(G) < (1/2 + 1/m)|V(G)|`, the formula is unsatisfiable ⟹ `τ(G) > (1 − 1/m)|V(G)|`." Corollary 1.2: "For every fixed real `α` with `1 ≤ α < 2`, approximating Vertex Cover within factor `α` is NP-hard."

**Lean.** OpenAI's list of formal proofs names a Lean proof of both statements ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/102.md), statement file `VertexCover.lean`). We did not run it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
