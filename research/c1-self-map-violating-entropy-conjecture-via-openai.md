---
rg: 2
id: c1-self-map-violating-entropy-conjecture-via-openai
kind: route
title: "OpenAI: a slow clock and spheres used as registers give a map of entropy zero that doubles a class in degree two"
target: c1-self-map-violating-the-entropy-conjecture
requires: []
---
**By citation.** OpenAI, [*A C^1 Counterexample to the Entropy Conjecture*](https://github.com/openai/math/tree/main/preprints/A-C1-Counterexample-to-the-Entropy-Conjecture-September-25-2026), 25 September 2026, Theorem 1.1.

> There are a positive integer q and a C^1 self-map f of the compact smooth manifold M = (R/100Z) x (S^2)^(q+1) such that
> h_top(f) = 0 and f_*: H_2(M; R) -> H_2(M; R) has eigenvalue 2.

This is the target.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/151.md)): the counterexample on a compact smooth manifold without boundary. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
