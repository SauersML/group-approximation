---
rg: 2
id: metric-k-median-threshold-via-openai
kind: route
title: "OpenAI: the approximation threshold for metric k-median"
target: metric-k-median-threshold-is-one-plus-two-over-e
requires: []
---
**By citation.** OpenAI, [*The approximation threshold for metric k-median*](https://github.com/openai/math/tree/main/preprints/The-Approximation-Threshold-for-Metric-k-Median-September-24-2026), 24 September 2026, Theorem 1.1 for part 1 and Corollary 1.2 for part 2.

- Corollary 1.2: "the infimum of deterministic polynomial-time approximation factors for metric k-median with specified candidate facilities is 1 + 2/e", if P is not NP.
- The running time in part 1 "may depend on" the fixed number.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/125.md)): both parts, and a randomized algorithm with a factor below `2`. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
