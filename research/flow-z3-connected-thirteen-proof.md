---
rg: 2
id: flow-z3-connected-thirteen-proof
kind: route
title: Contract to a reduced quotient, compare the density bound with discharging
target: flow-z3-connected-thirteen
requires: [flow-z3-reduced-density]
---
Delete loops. Among all partitions of V(G) in which every part is a single vertex or induces a Z_3-connected subgraph, choose one, P, with the fewest parts. Let Q = G/P without loops and let r be its number of vertices. Since G is not Z_3-connected, r ≥ 2.

**Q is reduced.** Suppose H is a Z_3-connected subgraph of Q with at least two vertices, and let X be the union of the parts that are vertices of H. Then G[X] is Z_3-connected: given a zero-sum boundary on X, orient the edges of G[X] between different parts that are not in H arbitrarily, choose the edges of H so that every part has the right total, and correct inside each part. Replacing the parts of H by X gives a partition with fewer parts, a contradiction.

**Edges from above.** Two parallel edges are Z_3-connected (they contribute 2, 0 or −2), so Q is simple. Cuts of Q are cuts of G, so all degrees in Q are at least 5 and r ≥ 6. By `flow-z3-reduced-density`, 2|E(Q)| ≤ 6r − 14.

**Edges from below.** Parts are connected, so bonds of Q are bonds of G. A cut of G with fewer than ten edges is a bond, being a disjoint union of bonds with at least five edges each. Let v be a vertex of Q of degree 5, so B = δ(v) is a bond of G. Call v crowded if at least two edges of B lie in other bonds of G of size 5, 6 or 7. Let e = vw ∈ B lie in no such bond. The cut δ(w) contains a bond B' of Q with e ∈ B'. If B' = B, all five edges at v would end at w, but Q is simple. So B' is another bond of G, and d(w) ≥ |B'| ≥ 8.
Give each vertex charge d(v). Every vertex w with d(w) ≥ 7 sends 1 − 6/d(w) along each of its edges and keeps 6. A vertex of degree 5 that is not crowded has at least four edges to vertices of degree at least 8, so it receives at least 4(1 − 6/8) = 1 and ends with at least 6. A crowded vertex ends with at least 5, and a vertex of degree 6 with at least 6. If k is the number of crowded vertices, 2|E(Q)| ≥ 6r − k.

Hence k ≥ 14. The parts of G that are crowded vertices of Q are pairwise disjoint and connected, with five boundary edges each, and have the stated property. ∎
