---
rg: 2
id: two-point-chowla-conjecture-holds-via-openai
kind: route
title: "OpenAI: ordinary two-point correlations of the Liouville function and of bounded multiplicative functions"
target: two-point-chowla-conjecture-holds
requires: []
---

**By citation.** OpenAI, [*Ordinary two-point correlations of multiplicative functions*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Ordinary-two-point-correlations-of-multiplicative-functions-September-24-2026/final.pdf), 24 September 2026, Theorems 1.1 and 1.2.

**The theorem in the source.** Theorem 1.1 (in words): there is an absolute constant `c > 0` such that for every fixed choice of integers `a_1, a_2 ≥ 1` and `b_1, b_2 ≥ 0` with `a_1 b_2 − a_2 b_1 ≠ 0` the sum of `λ(a_1 n + b_1) λ(a_2 n + b_2)` over `1 ≤ n ≤ X` is at most `C_{a_1,a_2,b_1,b_2} X/(log X)^c` in absolute value, for `X ≥ 3`. "For `a_1 = a_2 = 1` and `b_1 = 0`, `b_2 = h > 0`, this resolves the ordinary two-point Chowla conjecture, with a logarithmic saving."

**Lean.** OpenAI's list of formal proofs names a Lean proof of both theorems ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/007.md), statement file `OrdinaryTwoPointCorrelations.lean`). We did not run it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
