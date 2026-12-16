---
rg: 2
id: flow-z3-connected-sparse-five-bonds
kind: claim
title: A 5-edge-connected graph is Z_3-connected if all but at most ten of its 5-edge bonds have four edges lying in no other bond of size five, six or seven
---
**Statement.** Let G be a finite 5-edge-connected graph. Call a bond B with five edges *crowded* if at least two of its edges lie in other bonds of size 5, 6 or 7. If G has at most ten crowded bonds, then G is Z_3-connected: every boundary modulo 3 is the net outdegree modulo 3 of some orientation. In particular G has a nowhere-zero 3-flow.

**What it contains.**
- Every 6-edge-connected graph (Lovász, Thomassen, Wu, Zhang 2013).
- Every 5-edge-connected graph with at most ten 5-edge cuts. Chen and Ning had this for at most five.
- Every 5-edge-connected graph with no bond of size 6, 7 or 8 (Jafari, arXiv 2610.07034v3, Corollary 5.3). If two different 5-edge bonds shared an edge, their symmetric difference would be a nonempty cut with at most 8 edges, hence a bond because any two disjoint bonds have at least 10 edges, of even size 6 or 8. So the 5-edge bonds are pairwise disjoint and none is crowded.

It also allows bonds of sizes 6 and 7 that miss the 5-edge bonds, bonds of size 8 anywhere, and pairs of 5-edge bonds that share exactly one edge.

It does not contain the theorem of Jafari (arXiv 2610.07034v2, Corollary 14) for 5-edge-connected graphs with at most ten vertices of odd degree: such a graph can have more than ten crowded bonds.

**Limit.** In a 5-regular graph with more than two vertices all five edges at each vertex are shared, so the theorem covers only graphs with at most ten vertices there.
