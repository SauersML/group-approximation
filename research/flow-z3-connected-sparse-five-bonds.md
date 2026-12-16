---
rg: 2
id: flow-z3-connected-sparse-five-bonds
kind: claim
title: A 5-edge-connected graph without eleven disjoint vertex sets bounded by crowded 5-edge bonds is Z_3-connected
---
**Statement.** Let G be a finite 5-edge-connected graph. Call a bond with five edges *crowded* if at least two of its edges lie in other bonds of size 5, 6 or 7. If G does not have eleven pairwise disjoint vertex sets whose boundaries are crowded bonds, then G is Z_3-connected: every boundary modulo 3 is the net outdegree modulo 3 of some orientation. In particular G has a nowhere-zero 3-flow.

`flow-z3-connected-thirteen` replaces eleven by fourteen, using one more theorem from the literature.

**A neighbour that was there first.** Peiwei Wu and Qian Peng, *Three-flows with restrictions on bonds of orders eight, nine and ten*, Zenodo, 12 December 2026, https://doi.org/10.5281/zenodo.25119432. Their Theorem 2 says that a 5-edge-connected graph is Z_3-connected if a weighted count of certain bonds of the orders 8, 9 and 10 is small; at most 34 essential bonds of these orders are always enough. Our condition is about other bonds, those of the orders 5, 6 and 7. It covers graphs that their theorems do not cover, see the example with k ≥ 35 pairs in `flow-z3-connected-thirteen`. It does not contain their theorems.

**What it contains.**
- Every 6-edge-connected graph (Lovász, Thomassen, Wu, Zhang 2013).
- Every 5-edge-connected graph with at most ten 5-edge cuts, or with at most ten inclusion-minimal vertex sets of boundary 5. Jiaao Li (arXiv 2005.00297, Theorem 4(d-ii) and Corollary 7) had both with seven.
- Every 5-edge-connected graph with at most ten vertices of odd degree (Jafari, arXiv 2610.07034v2, Corollary 14), because a set with an odd boundary contains an odd number of them.
- Every 5-edge-connected graph with no bond of size 6, 7 or 8 (Jafari, arXiv 2610.07034v3, Corollary 5.3). If two different 5-edge bonds shared an edge, their symmetric difference would be a nonempty cut with at most 8 edges, hence a bond because any two disjoint bonds have at least 10 edges, of even size 6 or 8. So the 5-edge bonds are pairwise disjoint and none is crowded.

It also allows bonds of sizes 6 and 7 that miss the 5-edge bonds, bonds of size 8 anywhere, and pairs of 5-edge bonds that share an edge, as long as each 5-edge bond has at most one edge in other bonds of size 5, 6 or 7. For example, take four hubs and four adjacent pairs, and join every vertex of a pair to all hubs: there are eight 5-edge bonds and none is crowded.

**Limit.** In a 5-regular graph with more than two vertices all five edges at each vertex are shared, so the theorem covers only graphs with at most ten vertices there.
