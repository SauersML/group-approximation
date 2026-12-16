---
rg: 2
id: weisfeiler-leman-needs-n-to-the-k-time-via-openai
kind: route
title: "OpenAI: an unconditional time bound for Weisfeiler-Leman equivalence in fixed dimension"
target: weisfeiler-leman-equivalence-needs-n-to-the-k-time
requires: []
---
**By citation.** OpenAI, [*Unconditional time lower bounds for Weisfeiler–Leman equivalence*](https://github.com/openai/math/tree/main/preprints/Unconditional-time-lower-bounds-for-Weisfeiler-Leman-equivalence-September-25-2026), 25 September 2026, Theorem 1.1, and
OpenAI, [*Parity lifts and bounded-treewidth witnesses for Weisfeiler–Leman equivalence*](https://github.com/openai/math/tree/main/preprints/Parity-lifts-and-bounded-treewidth-witnesses-for-Weisfeiler-Leman-equivalence-September-25-2026), 25 September 2026, Theorems 1.2 and 1.3.

- "There are absolute constants c > 0 and k_0 with the following property. For every fixed integer k >= k_0 and every correct deterministic
  decider A for k-Weisfeiler-Leman equivalence, there is an integer n_0 = n_0(A, k) such that T_A(n) >= n^(ck) for every integer n >= n_0."
- The conditional paper says itself that the unconditional theorem supersedes its Theorem 1.3 for stable equivalence.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/133.md)): the unconditional bound, and the construction of the second paper without its time bounds. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
