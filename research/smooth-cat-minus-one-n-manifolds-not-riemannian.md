---
rg: 2
id: smooth-cat-minus-one-n-manifolds-not-riemannian
kind: claim
title: "In every dimension n >= 4 some closed smooth manifold has a locally CAT(-1) metric and the sphere as boundary at infinity, but no Riemannian metric of nonpositive curvature (the full question of Davis, Januszkiewicz and Lafont)"
distinct_from:
  smooth-cat-minus-one-4-manifold-not-riemannian: that is dimension 4, by links without empty squares, which do not exist in higher dimension; this is every dimension from 4 on, by another construction
  triangle-complexes-in-closed-cat-minus-one-manifolds: that is the construction of the manifolds; this adds a complex whose group fixes a point in every Hadamard manifold
---

For every `n >= 4` there is a closed smooth `n`-manifold `P` with the following properties.

1. `P` has a piecewise hyperbolic metric of curvature `<= -1`, so it is locally CAT(-1), and `pi_1(P)` is word-hyperbolic.
2. The universal cover of `P` is homeomorphic to `R^n`, and its boundary at infinity is homeomorphic to `S^(n-1)`.
3. `P` has no Riemannian metric of nonpositive sectional curvature. More strongly, `pi_1(P)` is not a subgroup of the fundamental group of any complete Riemannian manifold of nonpositive sectional curvature, of any dimension.

Route: `smooth-cat-minus-one-n-manifolds-not-riemannian-proof`.

**Why a subgroup is enough.** We do not claim that the whole group `pi_1(P)` has the fixed point property. Only the subgroup `H = pi_1(K)` has it: whenever `H` acts by isometries on a Hadamard manifold (complete, simply connected, of nonpositive curvature), some point is fixed by all of `H`. Suppose that `P` had a Riemannian metric of nonpositive curvature. It is complete, since `P` is closed, so the universal cover `Y` with this metric is a Hadamard manifold. `pi_1(P)` acts on `Y` by deck transformations. These are isometries, and none of them except the identity fixes a point. This is true for the elements of `H` in particular. But `H` has a fixed point in `Y`. So `H` would be trivial, and it is not, because the universal cover of `K` is unbounded. Nothing else about the position of `H` in `pi_1(P)` is used, only that `pi_1(K) -> pi_1(P)` is injective. This holds because `K` is locally convex in the locally CAT(-1) space `P` (Bridson and Haefliger, II.4.14).

**Easier input** (2026-12-16). The complex of triangles used in the proof can be replaced by the explicit one in `explicit-triangle-complex-with-fixed-points`. Then the theorem of Lubotzky, Phillips and Sarnak is not needed; everything else stays. An example cannot have links that are all orthogonal joins of circles and a round sphere: `orthogonal-cone-angles-smooth-to-riemannian`.

**Status** (2026-12-16): one AI referee who did not write it read this short proof in full; two AI referees, the second without knowing of the first, read the proof of `triangle-complexes-in-closed-cat-minus-one-manifolds` in full; all verdicts are "correct". All of them are AI agents of the same project as the author. No human expert has reviewed it, and it is not formalized.

**The question.** M. Davis, T. Januszkiewicz and J.-F. Lafont, *4-dimensional locally CAT(0)-manifolds with no Riemannian smoothings*, Duke Math. J. 161 (2012), 1--28, arXiv:1002.4235, end with: "Can one construct examples of smooth, locally CAT(-1)-manifolds `M^n` with the property that `d^infty M~` is homeomorphic to `S^(n-1)`, but which do not support any Riemannian metric of nonpositive
sectional curvature?" For closed manifolds the answer is yes exactly for `n >= 4`. In dimension at most 3 there is no such closed manifold: by geometrization a closed aspherical 3-manifold with hyperbolic group is hyperbolic, and for `n <= 2` this follows from the classification of surfaces.

**What was known for `n >= 5`.** Closed locally CAT(-1) manifolds that are not homotopy equivalent to a closed Riemannian manifold of negative curvature come from strict hyperbolization (Section 2 of the paper of 2012). For some of them the boundary at infinity is not a sphere. Others, of dimension `4k >= 8`, have a sphere at infinity, but are not homotopy equivalent to any closed smooth manifold
(A. Bartels, W. Lueck and S. Weinberger, arXiv:0911.3725, Example 5.2). So all three conditions together, smooth, a sphere at infinity and no Riemannian metric, are what is new here.

**What follows from known results.** Let `K` be a finite aspherical 2-complex whose group is nontrivial and hyperbolic, and has a fixed point whenever it acts by isometries on a Hadamard manifold. For `n >= 5` thicken `K` to a compact `n`-manifold with boundary and apply Theorem D of G. Avramidi, B. Okun and K. Schreve, arXiv:2301.06112. The result is a closed aspherical `n`-manifold with hyperbolic group that
contains the group of `K`, so its group is not the fundamental group of any complete Riemannian manifold of nonpositive curvature. Theorem D says nothing about a smooth structure, about the boundary at infinity or about a locally CAT(-1) metric. We found no short way to get such a metric from the literature. In dimension 3 the nearest result is J. Manning and L. Ruffoni, arXiv:2601.02655: closed negatively curved 3-pseudomanifolds, not manifolds, that contain a locally convex subspace, a thickened 2-complex, whose group has property (T). Such a subgroup alone does not exclude a Riemannian metric: J.-F. Lafont and L. Ruffoni, arXiv:2304.14946, Remarks 5.5 and 5.6, have closed Riemannian manifolds of negative curvature in every dimension from 9 on whose groups contain an infinite subgroup with property (T).

**Credit.** That a group with a fixed point on every Hadamard manifold obstructs such metrics is due to Gromov and to H. Izeki and S. Nayatani, and its use for closed aspherical manifolds is in I. Belegradek, *Topology of open nonpositively curved manifolds*, arXiv:1306.1256. The new part is the metric, that is `triangle-complexes-in-closed-cat-minus-one-manifolds`.

**Searched** on 2026-12-16: this graph, and the web and arXiv by web search, for smooth locally CAT(-1) manifolds with a sphere at infinity and no Riemannian metric, for texts that mention the paper of 2012, and for closed locally CAT(-1) manifolds that contain a given 2-complex. A second search on the same day, by another agent, went, by its report, through the titles of 22 papers that cite the paper of 2012, papers that cite seven neighbouring papers, and 11 full texts. We found no earlier answer. MathSciNet and Google Scholar were not searched.
