---
rg: 2
id: smooth-cat-minus-one-n-manifolds-not-riemannian-proof
kind: route
title: Put the Ramanujan triangle complex, whose group fixes a point in every Hadamard manifold, into a closed locally CAT(-1) n-manifold
target: smooth-cat-minus-one-n-manifolds-not-riemannian
requires:
  - triangle-complexes-in-closed-cat-minus-one-manifolds
  - large-links-do-not-give-riemannian-metrics
---

Let `K = K(Q, S)` be a complex as in part 2 of `large-links-do-not-give-riemannian-metrics`, for `s = 2 pi`. It is a finite connected simplicial complex. Its vertices are three copies `Q_1, Q_2, Q_3` of a finite group, and adjacent vertices are in different copies, so they are colored by `0, 1, 2`. Every vertex and every edge lies in a triangle, because `S` is not empty. Its triangles are hyperbolic with three angles `pi/4`, and every closed
geodesic in a vertex link has length at least `2 pi`, so every cycle there has at least 8 edges. Hence `triangle-complexes-in-closed-cat-minus-one-manifolds` applies. For every `n >= 4` it gives a closed smooth `n`-manifold `P` with 1 and 2, such that `pi_1(K)` is a subgroup of `pi_1(P)`.

3: `pi_1(K)` is not a subgroup of the fundamental group of a complete Riemannian manifold of nonpositive sectional curvature, by part 3 of `large-links-do-not-give-riemannian-metrics`. So `pi_1(P)` is not either. A Riemannian metric on the closed manifold `P` is complete, so `P` has none of nonpositive sectional curvature, for any smooth structure. The same holds for every manifold homotopy equivalent to `P`
and every complete metric on it. QED
