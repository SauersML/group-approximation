---
rg: 2
id: depth-three-lower-bound-beyond-square-root-via-openai
kind: route
title: "OpenAI: lower bounds for depth-three circuits beyond the square-root exponent"
target: depth-three-lower-bound-beyond-square-root
requires: []
---

**By citation.** OpenAI, [*Beyond the Square-Root Exponent for Depth-Three Boolean Circuits*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beyond-the-Square-Root-Exponent-for-Depth-Three-Boolean-Circuits-September-23-2026/main.pdf), 23 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1, in words: there are a language `L` and a deterministic polynomial-time machine deciding it such that `log_2 S_3(f_n)/√n → ∞`. "Equivalently, for every real `A > 0`, there is an integer `N_A` such that `S_3(f_n) > 2^{A√n}` for every `n ≥ N_A`."

**Lean.** OpenAI's list of formal proofs names a Lean proof of Theorem 1.1 ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/112.md), statement file `DepthThree.lean`). We did not run it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
