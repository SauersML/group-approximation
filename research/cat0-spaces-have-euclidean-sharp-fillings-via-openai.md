---
rg: 2
id: cat0-spaces-have-euclidean-sharp-fillings-via-openai
kind: route
title: "OpenAI: the sharp Euclidean filling inequality in CAT(0) spaces"
target: cat0-spaces-have-euclidean-sharp-fillings
requires: []
---

**By citation.** OpenAI, [*Sharp integral fillings in CAT(0) spaces*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Sharp-integral-fillings-in-CAT(0)-spaces-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1 and Corollary 1.2.

**The theorem in the source.** Theorem 1.1: "Let `X` be a proper CAT(0) space and `n ≥ 2` an integer. Every compactly supported `T ∈ I_n(X)` with `∂T = 0` admits a compactly supported `S ∈ I_{n+1}(X)` such that `∂S = T`, `M(S) ≤ c_n M(T)^{(n+1)/n}`." Here `c_n = 1 / ((n+1)^{(n+1)/n} ω_{n+1}^{1/n})`. "There is no restriction on the dimension of `X` or on the integer multiplicities of the currents. The coefficient is optimal."

**Lean.** OpenAI's list of formal proofs names a Lean proof of Theorem 1.1 and the optimality of the constant ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/337.md), statement files `SharpCAT0Filling.lean` and, for the optimality, `FillingCoefficient.lean`). We did not run it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
