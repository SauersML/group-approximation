---
rg: 2
id: primes-are-not-a-sum-of-two-sets-via-openai
kind: route
title: "OpenAI: Ostmann's conjecture"
target: primes-are-not-a-sum-of-two-sets
requires: []
---
**By citation.** OpenAI, [*The additive indecomposability of the primes*](https://github.com/openai/math/tree/main/preprints/the-additive-indecomposability-of-the-primes-September-24-2026), 24 September 2026, Theorem 1.1 (Ostmann's conjecture).

- With `P` for the set of primes: if `A` and `B` are sets of nonnegative integers with at least two elements each, then the symmetric difference of `A + B` and `P` is infinite. "Equivalently, every finite modification of P is additively indecomposable into two sets
  with at least two elements each."

This is the target.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/013.md)): the theorem. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
