---
rg: 2
id: flow-five-flow-sparse-three-bonds
kind: claim
title: A connected bridgeless graph without fifteen disjoint vertex sets bounded by crowded 3-edge bonds has a nowhere-zero 5-flow
---
**Statement.** Let G be a finite connected bridgeless graph. Call a bond with three edges *crowded* if at least two of its edges lie in other bonds with three edges. Suppose G does not have fifteen pairwise disjoint vertex sets whose boundaries are crowded bonds. Then G has a nowhere-zero 5-flow.

If moreover G is 3-edge-connected, then G is Z_5-connected: every boundary modulo 5 is realised by nonzero edge values.

**Special cases.** The hypothesis holds if G has at most fourteen crowded bonds, because fifteen disjoint sets in a connected graph have different boundaries. It also holds if G has at most fourteen vertices of odd degree, because a set with an odd boundary contains an odd number of them. For 3-edge-connected graphs this last case is Corollary 14 of Jafari (arXiv 2610.07034v2). A disconnected graph may be treated one component at a time.

**Examples.** Every bridgeless graph whose 3-edge bonds are pairwise edge-disjoint; every loopless 3-edge-connected graph in which every cut with at least two vertices on each side has at least four edges and each vertex of degree 3 has at most one neighbour of degree 3. For instance K_{3,t} with t ≥ 4 has t bonds of three edges and none is crowded, so there is no bound on the number of 3-edge bonds. That graph has two edge-disjoint spanning trees, so Jaeger's theorem already gives it a 4-flow. This is not so for a bipartite graph with 4k vertices of degree 3 and 3k of degree 4 whose only 3-edge cuts are at single vertices: it has 12k edges and two spanning trees need 14k − 2. The reviewer found one with k = 2 by computer.

**Relation to what is known** (search of 2026-12-15). Four-edge-connected graphs have nowhere-zero 4-flows (Jaeger). No result found allows an unbounded number of 3-edge bonds under a local condition of this kind. Catlin has results on bridgeless graphs with few 3-edge cuts; they were not opened or compared.

**Limit.** It says nothing about simple cubic graphs with more than fourteen vertices, to which Tutte's conjecture reduces.
