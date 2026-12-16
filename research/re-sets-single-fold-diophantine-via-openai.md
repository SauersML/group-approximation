---
rg: 2
id: re-sets-single-fold-diophantine-via-openai
kind: route
title: "OpenAI: Diophantine representations with one witness, with powers recovered from Pell equations and an elliptic curve"
target: re-sets-have-single-fold-diophantine-representations
requires: []
---
**By citation.** OpenAI, [*Single-fold Diophantine representations*](https://github.com/openai/math/tree/main/preprints/Single-fold-Diophantine-representations-September-24-2026), 24 September 2026.

- Theorem 1.1 is the statement: "For every integer n >= 1 and every recursively enumerable set S subset N^n, there are an integer
  m >= 1 and a polynomial P in Z[A_1, ..., A_n, W_1, ..., W_m] such that, for every a in N^n," the number of `w` in `N^m` with
  `P(a, w) = 0` is `1` for `a` in `S` and `0` otherwise.
- Corollary 1.2 is the consequence about algorithms.

The remark on groups on the target page is Theorem 1.1 with `n = 1`, applied to the set of numbers of trivial words, which is
recursively enumerable.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/242.md)): Theorem 1.1; the consequence about algorithms is not in it. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
