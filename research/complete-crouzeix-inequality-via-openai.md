---
rg: 2
id: complete-crouzeix-inequality-via-openai
kind: route
title: "OpenAI: the constant two for matrix-valued polynomials on the numerical range"
target: complete-crouzeix-inequality
requires: []
---
**By citation.** OpenAI, [*A direct proof of the complete Crouzeix inequality*](https://github.com/openai/math/tree/main/preprints/A-direct-proof-of-the-complete-Crouzeix-inequality-September-26-2026), 26 September 2026, Theorem 1.1.

> For every pair of positive integers n, m, every A in M_n(C), every nonnegative integer d, and every polynomial
> P(z) = sum_(k=0)^d B_k z^k with B_k in M_m(C), ||P[A]|| <= 2 max_(z in W(A)) ||P(z)||. The constant two cannot be decreased
> uniformly over n, m, and d.

This is the target for matrices. For bounded operators the source is OpenAI, [*The complete Crouzeix theorem: optimal similarity and a common positive boundary representation*](https://github.com/openai/math/tree/main/preprints/The-complete-Crouzeix-theorem-September-23-2026), 23 September 2026.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/325.md)): the inequality with the sharp constant for matrices, and for every bounded operator on a complex Hilbert space. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here. Of the companion paper we
read the abstract and the scope page only.
