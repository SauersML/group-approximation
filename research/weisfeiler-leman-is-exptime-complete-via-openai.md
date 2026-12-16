---
rg: 2
id: weisfeiler-leman-is-exptime-complete-via-openai
kind: route
title: "OpenAI: Weisfeiler-Leman equivalence and identification with the dimension as input"
target: weisfeiler-leman-equivalence-is-exptime-complete
requires: []
---
**By citation.** OpenAI, [*Variable-dimension Weisfeiler–Leman equivalence on general and subcubic graphs*](https://github.com/openai/math/tree/main/preprints/Variable-dimension-Weisfeiler-Leman-equivalence-on-general-and-subcubic-graphs-September-25-2026), 25 September 2026, Theorem 1.1 and Corollary 8.3, for part 1, and
OpenAI, [*The complexity of identifying a graph by Weisfeiler–Leman refinement*](https://github.com/openai/math/tree/main/preprints/The-complexity-of-identifying-a-graph-by-Weisfeiler-Leman-refinement-September-25-2026), 25 September 2026, Theorem 1.1 and Corollary 7.3, for part 2.

- Part 1: "Both WL-Equiv and Subcubic-WL-Equiv are EXPTIME-complete under deterministic polynomial-time many-one reductions."
- Part 2: "The following problem is EXPTIME-complete under deterministic polynomial-time many-one reductions: given a nonempty finite simple
  undirected uncolored graph G by its adjacency matrix and a positive integer k in binary, decide whether" the Weisfeiler--Leman dimension of
  `G` is at most `k`. The corollary has `k` in unary.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/133.md)): both parts, for `k` in binary. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
