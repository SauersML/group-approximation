---
rg: 2
id: coarse-erdos-posa-theorem
kind: claim
title: "Graphs without k distant fat cycles are quasi-isometric to graphs that become forests after removing O(k log k) vertices (Albrechtsen, Bonamy, Bourneuf and Davies)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Sandra Albrechtsen, Marthe Bonamy, Romain Bourneuf and James Davies, [*The coarse Erdős-Pósa theorem*](https://arxiv.org/abs/2609.29414), arXiv 2609.29414v1, 24 September 2026, Theorems 1.1 and 1.2.

**Statement.** Let `q` and `k` be positive integers and let `G` be a graph with no `q`-fat model of `k K_3`, the disjoint union of `k` triangles.
1. There is a set of `O(k log k)` vertices of `G` such that every `q`-fat model of `K_3` in `G` is within distance `O(q)` of it.
2. `G` is quasi-isometric, with constants `O(q)`, to a graph that has a set of `O(k log k)` vertices whose removal leaves a forest.
The implied constants do not depend on `G`, `q` and `k`.

**The question it answers.** The coarse Erdős-Pósa conjecture of Georgakopoulos and Papasoglu. For `k = 1` the statement is Manning's theorem: a connected graph without fat triangles is quasi-isometric to a tree.

**What it gives us.** If a Cayley graph of a finitely generated group has no `q`-fat model of `k K_3` for some `q` and `k`, then by Theorem 1.10 of the paper it is quasi-isometric to a tree, so the group is virtually free. The last step is the classical theorem on groups quasi-isometric to trees, not a result of the paper.
