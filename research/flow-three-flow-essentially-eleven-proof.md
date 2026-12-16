---
rg: 2
id: flow-three-flow-essentially-eleven-proof
kind: route
title: Split off the degree-4 vertices, then count edges in every quotient of the result
target: flow-three-flow-essentially-eleven
requires: [flow-interval-boundaries-from-trees, flow-mader-local-splitting]
---
A nowhere-zero 3-flow is the same as an orientation with net outdegree 0 modulo 3 at every vertex (a *good* orientation). Let G be a counterexample with fewest vertices, without loops.

**G is simple.** Contracting a connected set keeps both hypotheses, since separating edge sets of the quotient separate G in the same way. If u, v are joined by parallel edges, identify them. The quotient has a good orientation by minimality (or is one vertex). Orient all but two of the edges between u and v arbitrarily. Two parallel edges between u and v can contribute 2, 0 or −2 at u, which are all residues modulo 3, so the orientation lifts. Hence G is simple with minimum degree at least 4 and at least five vertices.

**Degrees.** For an edge uv, the set V ∖ {u,v} contains an edge (each vertex there has at least four neighbours), so d(u) + d(v) − 2 ≥ 11. (1)
Let S be the set of vertices of degree 4. It is independent and its neighbours have degree at least 9.

**Local connectivity.** For distinct x, y ∉ S: λ_G(x,y) ≥ min(d(x), d(y), 11). (2) Indeed a minimum x–y cut can be taken to be a bond. If it has fewer than 11 edges, one shore contains no edge; being connected it is a single vertex, x or y.

**Splitting.** Split off the vertices of S one after another by `flow-mader-local-splitting`. This is allowed: the current graph is still 4-edge-connected, because local connectivities between surviving vertices do not change, so a degree-4 vertex s is non-separating (each component of its deletion would send at least four edges to s); and S is independent, so earlier splittings leave the edges at s, and its four distinct neighbours, unchanged. No loops arise. Let J be the result, on V ∖ S. If S ≠ ∅ then |V(J)| ≥ 4. Degrees in J equal degrees in G, all at least 5; (2) holds with λ_J; and every edge of J joins vertices whose degrees sum to at least 13, by (1) for old edges and because new edges join vertices of degree at least 9.

**Counting.** We show that every partition P of V(J) satisfies e_J(P) ≥ 3(|P| − 1) − 2. Splitting a part into its components raises |P| and leaves e_J(P) unchanged, and |P| = 1 is trivial, so we may assume that the parts are connected in J and |P| = r ≥ 2. Let Q = J/P and let d_Q(X) be the degree of the part X. We need Σ_X (d_Q(X) − 6) ≥ −10. By (2), d_Q(X) ≥ min(d(x), d(y), 11) for x ∈ X, y ∉ X. Let A be the set of vertices of J of degree at least 8. Neighbours of a vertex of degree 5 lie in A.
Consider a part X disjoint from A. If X contains a vertex of degree 5, then X is that single vertex, since X is connected; so d_Q(X) = 5 and all its edges go to parts that meet A. Call X small. Otherwise all vertices of X have degree 6 or 7. Some vertex outside X has degree at least 6: if not, all vertices outside have degree 5 and have neighbours in A, but A would be empty. So d_Q(X) ≥ 6.
- *No part meets A.* Then there are no small parts and the sum is at least 0.
- *Exactly one part X_0 meets A.* Let k be the number of small parts. Then d_Q(X_0) ≥ max(4, 5k), and the sum is at least −k + max(4, 5k) − 6 ≥ −2.
- *At least two parts meet A.* Each of them has degree D ≥ 8 by (2). Let each send 1/5 along every edge to a small part. A small part ends with 5 + 5/5 = 6. A part of degree D ≥ 8 keeps at least 4D/5 > 6. All other parts have at least 6. The sum is at least 0.

**Conclusion.** Cuts of J have at least 4 ≥ 2 edges, so `flow-interval-boundaries-from-trees` with q = 3, L = 1, a_e = 1 gives J a good orientation. Replace each new edge x → y by the path x → s → y. Boundary values elsewhere are unchanged and each s ∈ S has two edges in and two out. So G has a good orientation, a contradiction. ∎
