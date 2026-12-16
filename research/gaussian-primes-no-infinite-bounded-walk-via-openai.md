---
rg: 2
id: gaussian-primes-no-infinite-bounded-walk-via-openai
kind: route
title: "OpenAI: the Gaussian moat conjecture in its uniform form"
target: gaussian-primes-have-no-infinite-bounded-walk
requires: []
---
**By citation.** OpenAI, [*Bounded-Step Walks on Gaussian Primes*](https://github.com/openai/math/tree/main/preprints/Bounded-Step-Walks-on-Gaussian-Primes-September-26-2026), 26 September 2026, Theorem 1.1.

> For every finite real D there is a finite B_D such that every connected component of G_D has at most B_D vertices. The bound is independent of the starting prime and includes primes on the coordinate axes. Consequently every sequence of distinct Gaussian primes whose
> successive distances are at most D has at most B_D terms.

This is the target.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/028.md)): the theorem. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
