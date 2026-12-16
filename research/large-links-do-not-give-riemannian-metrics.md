---
rg: 2
id: large-links-do-not-give-riemannian-metrics
kind: claim
title: "No amount of room in the links gives a Riemannian metric: for every s some finite locally CAT(-1) complex has vertex links without closed geodesics shorter than s, and its group fixes a point in every Hadamard manifold"
distinct_from:
  three-vertex-cat-minus-one-complex-fixed-points: there the shortest closed geodesics in the links have length exactly 2 pi; here they are as long as we like
  smooth-cat-minus-one-4-manifold-not-riemannian: that gives one closed 4-manifold without a Riemannian metric of nonpositive curvature; this shows that larger links do not remove the obstruction
---

The natural hope is that enough room in the links is enough: if the closed geodesics in the vertex links of a locally CAT(-1) complex are much longer than `2 pi`, the complex should thicken to a complete Riemannian manifold of nonpositive curvature.
This is false already for complexes of dimension 2, however long the closed geodesics are.

**A complex from a group and a subset.** Let `Q` be a finite group and `S` a subset. `K(Q, S)` is the simplicial complex whose vertices are three copies `Q_1, Q_2, Q_3` of `Q`. Any two vertices in
different copies span an edge, and `a` in `Q_1`, `b` in `Q_2`, `c` in `Q_3` span a triangle if and only if `abc` lies in `S`. `L(Q, S)` is the bipartite graph on two copies of `Q` in which `u` and `v` are joined
if and only if `uv` lies in `S`.

**Statement.**

1. Every vertex link of `K(Q, S)` is isomorphic to `L(Q, S)`.
2. For every `s > 0` there are `Q` and `S`, with `S` of 18 elements, such that `K = K(Q, S)`, made of hyperbolic triangles with three angles `pi/4`, is locally CAT(-1), every closed geodesic in every vertex link has
   length at least `s`, and every action of `pi_1(K)` by isometries on a Hadamard manifold, of any dimension, has a fixed point.
3. So `pi_1(K)` is not a subgroup of the fundamental group of any complete Riemannian manifold of nonpositive sectional curvature. There is a closed smooth 4-manifold with a locally CAT(-1) metric that has a subcomplex homeomorphic to `K` as a
   retract, and it has no Riemannian metric of nonpositive curvature. (The subcomplex carries another metric than `K`.)

Route: `large-links-do-not-give-riemannian-metrics-proof`.

**Meaning.** For 2-complexes no lower bound on the length of closed geodesics in the vertex links is enough for a thickening to a complete Riemannian manifold of nonpositive curvature, of any dimension.
Nothing is said about the links of the 4-manifold in part 3. What matters in the example is the first eigenvalue of the
links: above `1/2` the fixed point is forced.

**Credit.** The graphs are the Ramanujan graphs of A. Lubotzky, R. Phillips and P. Sarnak, Combinatorica 8 (1988), 261--277. Hyperbolic groups that act on a CAT(-1) complex of triangles with such links are in A. Lubotzky, J. F.
Manning and H. Wilton, *Generalized triangle groups, expanders, and a problem of Agol and Wise*, arXiv:1702.08200; those groups have finite vertex stabilizers, and the paper asks whether they are virtually torsion-free. Another construction of negatively curved complexes of triangles with prescribed links is in W. Ballmann and J. Swiatkowski, Geom. Funct. Anal. 7 (1997), 615--645, Theorem 2. That small cancellation of any strength is
compatible with such a fixed point property goes back to M. Gromov, *Random walk in random groups* (2003). The fixed point theorem is that of Izeki and Nayatani, see `three-vertex-cat-minus-one-complex-fixed-points`. The complex `K(Q, S)` is so
simple that it may well be known; we found no source for it.
