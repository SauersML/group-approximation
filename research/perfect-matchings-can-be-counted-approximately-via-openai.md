---
rg: 2
id: perfect-matchings-can-be-counted-approximately-via-openai
kind: route
title: "OpenAI: a fully polynomial randomized approximation scheme for perfect matchings in general graphs"
target: perfect-matchings-can-be-counted-approximately
requires: []
---

**By citation.** OpenAI, [*A Fully Polynomial Randomized Approximation Scheme for Perfect Matchings in General Graphs*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-Fully-Polynomial-Randomized-Approximation-Scheme-for-Perfect-Matchings-in-General-Graphs-September-23-2026/main.pdf), 23 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1, in words: there is a uniform randomized algorithm which, given `G` and rational `0 < ε < 1`, `0 < δ < 1/2`, returns a nonnegative rational number that lies between `(1 − ε)Z(G)` and `(1 + ε)Z(G)` with probability at least `1 − δ`. "If `Z(G) = 0`, the output is zero with certainty."

**Lean.** OpenAI's list of formal proofs names a Lean proof of Theorem 1.1 ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/113.md), statement file `MatchingFPRAS.lean`). We did not run it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
