---
rg: 2
id: alon-friedland-kalai-divisibility-conjecture-is-false
kind: claim
title: "Some multigraph with 265 vertices and 1326 edges, more than 5 per vertex, has no nonempty subgraph with all degrees divisible by 6 (Ning)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Bo Ning, [*Counterexamples to the Alon-Friedland-Kalai conjecture*](https://arxiv.org/abs/2612.06621), arXiv 2612.06621v1, 3 December 2026, Theorems 3 and 4.

**Statement.** 1. There is a multigraph without loops with 265 vertices and 1326 edges in which no subgraph with at least one edge has all degrees divisible by 6. There are also simple bipartite graphs of this kind with more than 5 edges per vertex.
2. Let `k ≥ 3`. Every multigraph without loops on `n ≥ 3` vertices with more than `(k-1)n` edges has a subgraph with at least one edge and all degrees divisible by `k` if and only if the Davenport constant of `C_k^r` is `r(k-1) + 1` for all `r`.

**The question it answers.** Alon, Friedland and Kalai conjectured that more than `(k-1)n` edges always suffice, and proved it for prime powers `k`. So 6 is the least `k` for which it fails.

**What it gives us.** The failure for the Davenport constant is in `davenport-constant-can-exceed-the-expected-value`; by part 2 the conjecture on graphs fails for every `k > 1` that is not a prime power.
