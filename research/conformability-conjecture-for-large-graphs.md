---
rg: 2
id: conformability-conjecture-for-large-graphs
kind: claim
title: "For large n the graphs on n vertices with maximum degree Δ ≥ (n+1)/2 that have a total colouring with Δ + 1 colours are those predicted by the corrected Conformability Conjecture (Chen, Folz and Shan)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Guantao Chen, Frederic Folz and Songling Shan, [*A proof of the Conformability Conjecture*](https://arxiv.org/abs/2612.08238), arXiv 2612.08238v1, 4 December 2026, Theorem 1.1 and Corollary 1.2.

**Statement.** A graph `H` of maximum degree `Δ` is conformable if it has a proper colouring of the vertices with `Δ + 1` colours in which at most `Σ_v (Δ - deg v)` colour classes, empty ones included, have a size of the other parity than the number of vertices of `H`. There is `n_0` such that for every graph `G` with `n ≥ n_0` vertices and maximum degree `Δ` the following holds.
1. Let `Δ ≥ (n+1)/2`. Then `G` has a total colouring with `Δ + 1` colours if and only if every subgraph of maximum degree `Δ` is conformable and, when `Δ` is even, `G` does not contain the graph obtained from the complete graph on `Δ + 1` vertices by subdividing one edge once.
2. If `Δ ≥ (n-1)/2`, then `G` has a total colouring with `Δ + 2` colours.

**The question it answers.** Chetwynd and Hilton conjectured part 1 without the condition for even `Δ`; Chen and Fu found that obstruction, and Hamilton, Hilton and Hind stated the corrected form.

**What it gives us.** For large maximum degree without a condition on `n` part 2 is in `total-colouring-conjecture-for-large-maximum-degree`.
