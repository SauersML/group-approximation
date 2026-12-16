---
rg: 2
id: large-links-do-not-give-riemannian-metrics-proof
kind: route
title: Call three elements of a group a triangle if their product lies in a set of Ramanujan generators
target: large-links-do-not-give-riemannian-metrics
requires:
  - three-vertex-cat-minus-one-complex-fixed-points
  - two-complex-cat-minus-one-closed-4-manifold-retract
---

**1. The links.** The link of `a` in `Q_1` has the vertices `b` in `Q_2` and `c` in `Q_3`, and `b, c` are joined if `abc` lies in `S`. The bijection `b -> u = ab`, `c -> v = c` identifies it with `L(Q, S)`. For `b` in `Q_2` use
`a -> u = ab`, `c -> v = c`, and for `c` in `Q_3` use `a -> u = a`, `b -> v = bc`. If `S` has `k` elements, `L(Q, S)` is `k`-regular and every edge of `K(Q, S)` lies in exactly `k` triangles.

**2. Choice of `Q` and `S`.** Let `q` be a prime with `q = 1` modulo `68`; there are infinitely many. Then `17` and `q` are `1` modulo `4`, and `17` is a square modulo `q` by reciprocity. Lubotzky, Phillips and Sarnak give a set `S = S^(-1)`
of `18` elements of `Q = PSL_2(F_q)` such that the Cayley graph `X`, with an edge between `w` and `xw` for `w` in `Q` and `x` in `S`, is connected, not bipartite, has girth at least `2 log_17(q)`, and all its eigenvalues except the simple eigenvalue
`18` have absolute value at most `2 * 17^(1/2)`.

In `L(Q, S)` write the second kind of vertices as `v = w^(-1)`. Then `u` and `v` are joined if and only if `u` lies in `S w`. So the matrix between the two sides of `L(Q, S)` is the adjacency matrix of `X`, and `L(Q, S)` is the bipartite double
cover of `X`.

- *First eigenvalue.* The second singular value of that matrix is at most `2 * 17^(1/2)`. So `L(Q, S)` is connected, and in the notation of `three-vertex-cat-minus-one-complex-fixed-points-pf`, Step 2,
  `lambda(L(Q, S)) >= 1 - 2 * 17^(1/2) / 18 > 0.54`.
- *Girth.* A closed path without backtracking in `L(Q, S)` maps to one of the same length in `X`, and that contains a cycle. So the girth of `L(Q, S)` is at least `2 log_17(q)`.

Take `q` so large that `2 log_17(q) * pi/4 >= max(s, 2 pi)`. Hyperbolic triangles with three angles `pi/4` exist, since `3 pi/4 < pi`. With them all closed geodesics in the links of `K = K(Q, S)` have length at least `max(s, 2 pi)`. So `K` is
locally CAT(-1). `K` is finite and connected.

*Fixed points.* Step 3 of `three-vertex-cat-minus-one-complex-fixed-points-pf` applies to `pi_1(K)` and the universal cover of `K`, with `lambda = 0.51`: the action is free and cocompact, the links are connected with first eigenvalue above `0.54`, and
the universal cover is a simplicial complex for the reasons given there (the ends of an edge lie in different copies of `Q`; edges are the geodesics between their ends; a link has no double edges).

**3.** `K` is not simply connected, because its universal cover is unbounded: every edge lies in at least two triangles, so geodesics can be extended. The fundamental group of a complete Riemannian manifold of nonpositive curvature acts freely on a
Hadamard manifold. So it does not contain `pi_1(K)`. By `two-complex-cat-minus-one-closed-4-manifold-retract` there is a closed PL 4-manifold with a piecewise hyperbolic metric of curvature `<= -1` that has a copy of `K` as a retract. It
has a smooth structure, as PL 4-manifolds do, and its group contains `pi_1(K)`. QED

A small program checked part 1 for `Q = PSL_2(F_5)` and a random `S`, and the eigenvalue bound for the generators of Lubotzky, Phillips and Sarnak with `(17, q) = (17, 13)`, a case with small girth. The proof does not use it.
