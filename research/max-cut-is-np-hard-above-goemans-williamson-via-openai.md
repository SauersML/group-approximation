---
rg: 2
id: max-cut-is-np-hard-above-goemans-williamson-via-openai
kind: route
title: "OpenAI: a direct proof of optimal hardness for Max-Cut, with the gap (1 + t)/2 - eps against 1/2 + arcsin(t)/pi + eps"
target: max-cut-is-np-hard-above-goemans-williamson
requires: []
---

**By citation.** OpenAI, [*A Direct Proof of Optimal Max-Cut Hardness*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-Direct-Proof-of-Optimal-Max-Cut-Hardness-September-23-2026/paper.pdf), 23 September 2026, Theorems 1.1 and 1.2.

**The theorem in the source.** Theorem 1.1: "For every fixed `α` with `α_GW < α ≤ 1`, it is NP-hard to approximate Max-Cut within a factor of `α`. This holds for simple unweighted graphs."

**Lean.** OpenAI's list of formal proofs names a Lean proof of Theorem 1.1 ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/102.md), statement file `OptimalMaxCut.lean`). We did not run it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
