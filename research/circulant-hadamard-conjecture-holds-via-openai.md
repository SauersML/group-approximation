---
rg: 2
id: circulant-hadamard-conjecture-holds-via-openai
kind: route
title: "OpenAI: there is no circulant Hadamard matrix of order above four"
target: circulant-hadamard-conjecture-holds
requires: []
---

**By citation.** OpenAI, [*The circulant Hadamard conjecture*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-circulant-Hadamard-conjecture-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1 and Corollary 1.2.

**The theorem in the source.** Theorem 1.1: "For a positive integer `n`, a real circulant Hadamard matrix of order `n` exists if and only if `n ∈ {1, 4}`." Corollary 1.2: "For an integer `n > 1`, a Barker sequence of length `n` exists if and only if `n ∈ {2, 3, 4, 5, 7, 11, 13}`."

**Lean.** OpenAI's list of formal proofs names a Lean proof of Theorem 1.1 and of the corollary for even lengths ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/179.md), statement file `CirculantHadamard.lean`). We did not run it. The corollary for even lengths has its own statement file, `EvenBarker.lean`.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
