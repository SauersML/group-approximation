---
rg: 2
id: flow-five-flow-sparse-three-bonds
kind: claim
title: A bridgeless graph has a nowhere-zero 5-flow if all but at most fourteen of its 3-edge bonds have two edges lying in no other 3-edge bond
---
**Statement.** Let G be a finite bridgeless graph. Call a bond B with three edges *crowded* if at least two of its edges lie in other bonds with three edges. If G has at most fourteen crowded bonds, then G has a nowhere-zero 5-flow.

If moreover G is 3-edge-connected, then G is Z_5-connected: every boundary modulo 5 is realised by nonzero edge values.

**Examples.** Every bridgeless graph whose 3-edge bonds are pairwise edge-disjoint; every loopless 3-edge-connected graph in which every cut with at least two vertices on each side has at least four edges and each vertex of degree 3 has at most one neighbour of degree 3. For instance K_{3,t} with t ≥ 4 has t bonds of three edges and none is crowded. There is no bound on the number of 3-edge bonds or of odd-degree vertices.

**Relation to what is known** (search of 2026-12-15). Jafari (arXiv 2610.07034v2, Corollary 14) proves Z_5-connectivity for 3-edge-connected graphs with at most fourteen vertices of odd degree. Four-edge-connected graphs have nowhere-zero 4-flows (Jaeger). Neither statement contains the other: a graph can have two vertices of odd degree and more than fourteen crowded bonds. No result found allows an unbounded number of 3-edge bonds under a local condition of this kind.

**Limit.** It says nothing about cubic graphs with more than fourteen vertices, to which Tutte's conjecture reduces.
