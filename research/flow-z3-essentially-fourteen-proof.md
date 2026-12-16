---
rg: 2
id: flow-z3-essentially-fourteen-proof
kind: route
title: A minimal counterexample is simple, has too few edges for three trees and too many by discharging
target: flow-z3-essentially-fourteen
requires: [flow-interval-boundaries-from-trees]
---
Use `flow-interval-boundaries-from-trees` with q = 3, L = 1 in the form: a graph H in which every partition P has e(P) ≥ 3(|P| − 1) is Z_3-connected (values 1 and 2 ≡ −1). Two parallel edges are also Z_3-connected, since they contribute 2, 0 or −2 at an end, which are all residues modulo 3.

Let G be a counterexample with fewest vertices; delete loops. If X ⊂ V spans a connected subgraph, G/X is again 4-edge-connected and essentially 14-edge-connected: deleting edges that separate G/X, or that leave two edge-containing components of it, does the same in G. If H is a Z_3-connected subgraph with at least two vertices, then G/V(H) is Z_3-connected by minimality or has one vertex; realise the summed boundary there, orient the remaining edges inside V(H) arbitrarily, and correct inside H. So G would be Z_3-connected. Hence G has no such subgraph.

**Few edges.** For Y ⊆ V with |Y| ≥ 2 the number e(Y) of edges inside Y is less than 3(|Y| − 1). Otherwise take such a Y with |Y| minimal. For a partition of Y into r ≥ 2 parts Y_i, e(Y_i) ≤ 3(|Y_i| − 1), so at least 3(|Y| − 1) − Σ3(|Y_i| − 1) = 3(r − 1) edges of G[Y] cross. So G[Y] is Z_3-connected, a contradiction. Thus |E(G)| < 3(n − 1) where n = |V|.

**Many edges.** G is simple with minimum degree at least 4, so n ≥ 5. Let uv be an edge. V ∖ {u,v} contains an edge, since each of its vertices has at least four neighbours and at most two of them are u, v. So δ({u,v}) leaves two components containing edges, and d(u) + d(v) − 2 ≥ 14. Hence neighbours of a vertex of degree 4 have degree at least 12, and neighbours of a vertex of degree 5 have degree at least 11.
Give each vertex charge d(v). Each vertex sends 1/2 to each neighbour of degree 4 and 1/5 to each neighbour of degree 5. Vertices of degree 4 and 5 end with 4 + 4/2 = 6 and 5 + 5/5 = 6. A vertex of degree at least 12 sends at most d/2 ≤ d − 6. A vertex of degree 11 has no neighbour of degree 4 and sends at most 11/5 < 5. Vertices of degree 6 to 10 send nothing. So 2|E(G)| ≥ 6n, contradicting |E(G)| < 3(n − 1). ∎
