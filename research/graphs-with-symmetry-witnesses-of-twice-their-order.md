---
rg: 2
id: graphs-with-symmetry-witnesses-of-twice-their-order
kind: claim
title: "The finite graphs that embed in a graph of at most twice their order in which all their partial isomorphisms extend are classified, and the n x n rook graphs refute a conjecture on them (Bradley-Williams, Brenner, Cameron and Hubička)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: David Bradley-Williams, Sofia Brenner, Peter J. Cameron and Jan Hubička, [*Graphs with small EPPA witnesses*](https://arxiv.org/abs/2612.19397), arXiv 2612.19397v1, 11 December 2026, Theorem 1.3.

**Statement.** A finite graph `H` is an EPPA witness for an induced subgraph `G` if every isomorphism between induced subgraphs of `G` extends to an automorphism of `H`.
1. The paper lists all pairs of a finite vertex-transitive graph `H` and an induced subgraph `G` with `|H| ≤ 2|G|` such that `H` is an EPPA witness for `G`.
2. One family in the list: `H` is the line graph of the complete graph on `n ≥ 5` vertices and `G` is the line graph of a triangle-free graph on the same vertices with at least `n(n-1)/4` edges.

**The question it answers.** It extends the classification of finite homogeneous graphs by Gardiner (1976), the case `G = H`. Part 2 refutes a conjecture of Bradley-Williams, Cameron, Hubička and Konečný: a graph on `n` vertices either is an induced subgraph of a finite homogeneous graph or has only EPPA witnesses of order at least a constant times `n^2`. The `n x n` rook graph, the line graph of the complete bipartite graph with `n + n` vertices, has a witness with `n(2n-1)` vertices, fewer than twice its own `n^2` (for `n = 3` the rook graph is itself homogeneous, so the counterexamples have `n ≥ 4`).

**What it gives us.** No page here uses it yet.
