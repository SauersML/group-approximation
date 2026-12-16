---
rg: 2
id: zero-entropy-without-smooth-volume-model-via-openai
kind: route
title: "OpenAI: a switching estimate for smooth volume, and a system of entropy zero that violates it"
target: zero-entropy-system-without-smooth-volume-model
requires: []
---
**By citation.** OpenAI, [*A zero-entropy system without a smooth positive-volume model*](https://github.com/openai/math/tree/main/preprints/A-finite-entropy-system-without-a-smooth-positive-volume-model-September-25-2026), 25 September 2026, Theorem 1.1.

> There exists an ergodic invertible measure-preserving transformation (X, mu, T) of a standard nonatomic probability space such
> that h_mu(T) = 0 and (X, mu, T) is not measurably conjugate, on invariant conull sets, to any C^infinity diffeomorphism of a
> compact finite-dimensional manifold preserving a strictly positive smooth probability density. The manifold may have smooth
> boundary and need not be orientable.

This is the target. The restriction under "Not said" is stated in the introduction of the paper.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/152.md)): the same with finite entropy in place of entropy zero. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
