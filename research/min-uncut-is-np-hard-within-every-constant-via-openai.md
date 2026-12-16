---
rg: 2
id: min-uncut-is-np-hard-within-every-constant-via-openai
kind: route
title: "OpenAI: constant-factor hardness of Min-UnCut on simple undirected unweighted graphs"
target: min-uncut-is-np-hard-within-every-constant
requires: []
---

**By citation.** OpenAI, [*Constant-factor hardness of Min-UnCut*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Constant-factor-hardness-of-Min-UnCut-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1: "For every fixed integer `K ≥ 2`, there is a deterministic polynomial-time many-one reduction mapping a 3SAT formula `φ` to a pair `(G, k)`, where `G` is an explicit finite simple undirected unweighted graph and `k ≥ 1` is a binary-encoded integer, such that `φ` satisfiable ⟹ `OPT_uncut(G) ≤ k`, `φ` unsatisfiable ⟹ `OPT_uncut(G) > Kk`."

**Lean.** OpenAI's list of formal proofs names a Lean proof of this theorem ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/102.md), statement file `MinUncut.lean`). We did not run it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
