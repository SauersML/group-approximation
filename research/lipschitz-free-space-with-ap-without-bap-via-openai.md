---
rg: 2
id: lipschitz-free-space-with-ap-without-bap-via-openai
kind: route
title: "OpenAI: blocks of uniformly discrete spaces whose free spaces resist approximation with bounded norms"
target: lipschitz-free-space-with-ap-but-without-bap
requires: []
---
**By citation.** OpenAI, [*A uniformly discrete counterexample to bounded approximation in Lipschitz-free spaces*](https://github.com/openai/math/tree/main/preprints/Failure-of-Bounded-Approximation-in-a-Lipschitz-Free-Space-over-a-Uniformly-Discrete-Metric-Space-September-26-2026), 26 September 2026.

- Theorem 1.1 is part 1: "There is a countable, unbounded, nonproper pointed metric space (M, d, o) such that d(x, y) >= 1 for
  distinct points and F(M) has AP but fails lambda-BAP for every finite lambda >= 1."
- Corollary 1.3 is part 2. Its constant is `B_p = 300 p^2 + 150 p + 5`.
- Part 3 is in the introduction and in Section 2.4 there; it uses a theorem of Kalton on nets.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/330.md)): parts 1 and 2; part 3 is not mentioned. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
