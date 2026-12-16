---
rg: 2
id: bounded-riesz-transforms-rectifiability-via-openai
kind: route
title: "OpenAI: the question of David and Semmes in higher codimension"
target: bounded-riesz-transforms-give-rectifiability
requires: []
---
**By citation.** OpenAI, [*Riesz transforms and uniform rectifiability in higher codimension*](https://github.com/openai/math/tree/main/preprints/Riesz-transforms-and-uniform-rectifiability-in-higher-codimension-September-24-2026), 24 September 2026, Theorem 1.3.

> Let d >= 4 and 2 <= n <= d - 2 be integers. Let mu be an n-Ahlfors-David regular Radon measure on R^d satisfying (1.2). Then mu is uniformly n-rectifiable in the sense of Definition 1.2. Its constants theta and M can be chosen in terms of d, n, C_AD and C_R alone.

Here (1.2) is the uniform bound for the truncated transforms, `C_AD` the constant of regularity and `C_R` the bound. This is the target.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/081.md)): the theorem. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
