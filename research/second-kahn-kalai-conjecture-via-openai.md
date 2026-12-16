---
rg: 2
id: second-kahn-kalai-conjecture-via-openai
kind: route
title: "OpenAI: the threshold of a subgraph and the expectation threshold differ by one logarithm"
target: second-kahn-kalai-conjecture
requires: []
---
**By citation.** OpenAI, [*The second Kahn–Kalai conjecture*](https://github.com/openai/math/tree/main/preprints/The-second-Kahn-Kalai-conjecture-September-24-2026), 24 September 2026, Theorem 1.1.

- "For every n >= 2 and every finite simple graph H with h = e(H) >= 1 edges and at most n vertices," the upper bound of the target, with the minimum of it and `1`. The paper remarks that Kahn and Kalai use expected
  count one instead of one half, and that this changes `p_E` by a factor of at most two.
- The lower bound is the first moment: at `p_c` a copy of `H`, and so of each of its subgraphs, occurs with probability one half.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/176.md)): the comparison of the two thresholds with some universal constant. The page does not name the
number `2048 e^50`. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
