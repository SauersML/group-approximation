---
rg: 2
id: metric-entropy-duality-fails-via-openai
kind: route
title: "OpenAI: convex bodies that are hard to cover by cubes although the polar problem is easy"
target: metric-entropy-duality-fails
requires: []
---
**By citation.** OpenAI, [*Counterexamples to the duality conjecture for metric entropy*](https://github.com/openai/math/tree/main/preprints/Counterexamples-to-the-duality-conjecture-for-metric-entropy-September-24-2026), 24 September 2026, Theorem 1.1.

> For every a, b >= 1, there are a positive integer n and an origin-symmetric convex body K in R^n such that, with L = [-1, 1]^n,
> log N(K, L) > b log N(L°, a^(-1) K°).

This is the target. Logarithms are natural.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/329.md)): the theorem, and one more construction in which the logarithm for the polars, divided by the one for the bodies, tends to zero as the dimension grows. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
