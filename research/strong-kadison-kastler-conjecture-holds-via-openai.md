---
rg: 2
id: strong-kadison-kastler-conjecture-holds-via-openai
kind: route
title: "OpenAI: closeness of the unit balls gives a conjugating unitary near 1, with one tolerance for all von Neumann algebras"
target: strong-kadison-kastler-conjecture-holds
requires: []
---

**By citation.** OpenAI, [*Universal strong Kadison–Kastler stability*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Universal-strong-Kadison-Kastler-stability-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1: "For every `ε > 0` there is `δ = δ(ε) > 0` such that the following holds. If `H` is any complex Hilbert space and `M, N ⊆ B(H)` are unital von Neumann algebras with identity `I_H` and `d(M, N) < δ`, there is a unitary `u ∈ B(H)` satisfying `uMu* = N`, `||u − I_H|| < ε`."

**Lean.** OpenAI's list of formal proofs names a Lean proof of this theorem ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/289.md), statement file `StrongKadisonKastler.lean`). We did not run it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
