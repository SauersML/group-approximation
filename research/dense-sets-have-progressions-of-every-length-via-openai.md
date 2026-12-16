---
rg: 2
id: dense-sets-have-progressions-of-every-length-via-openai
kind: route
title: "OpenAI: quasipolynomial bounds for arithmetic progressions of every fixed length"
target: dense-sets-have-progressions-of-every-length
requires: []
---

**By citation.** OpenAI, [*Quasipolynomial Bounds for Arithmetic Progressions*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1 and Corollary 1.2.

**The theorem in the source.** Theorem 1.1: "For each fixed integer `k ≥ 3` there are constants `C_k, c_k, ε_k > 0` such that, for every `N ≥ 2`, `r_k(N) ≤ C_k N exp(−c_k (log N)^{ε_k})`." Corollary 1.2: "Every set `A ⊆ N` with `∑_{a∈A} 1/a = ∞` contains nonconstant arithmetic progressions of every finite length."

**Lean.** OpenAI's list of formal proofs names a Lean proof of the consequence for sums of reciprocals (Corollary 1.2), not of the bound, ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/159.md), statement file `ErdosReciprocal.lean`). We did not run it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
