---
rg: 2
id: bruhat-interval-determines-kl-polynomial-via-openai
kind: route
title: "OpenAI: the order of a Bruhat interval determines its Kazhdan-Lusztig polynomial, in every Coxeter group"
target: bruhat-interval-determines-kl-polynomial
requires: []
---

**By citation.** OpenAI, [*Combinatorial invariance of Kazhdan–Lusztig polynomials*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Combinatorial-Invariance-of-Kazhdan-Lusztig-Polynomials-September-24-2026/paper.pdf), 24 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1: "Let `(W, S)` and `(W', S')` be arbitrary Coxeter systems, and let `u ≤ b` in `W` and `u' ≤ b'` in `W'`. If `ι : [u, b] → [u', b']` is an isomorphism of abstract Bruhat interval posets, then their equal-parameter Kazhdan–Lusztig polynomials satisfy `P^W_{u,b}(q) = P^{W'}_{u',b'}(q)`."

**Lean.** OpenAI's list of formal proofs names a Lean proof of this theorem ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/168.md), statement file `KLInvariance.lean`). We did not run it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
