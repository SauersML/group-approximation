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

**Status** (2026-12-16): one AI referee who did not write it read this short proof in full; two AI referees, the second without knowing of the first, read the proof of `triangle-complexes-in-closed-cat-minus-one-manifolds` in full; all verdicts are "correct". No human expert has reviewed it, and it is not formalized.

**The question.** M. Davis, T. Januszkiewicz and J.-F. Lafont, *4-dimensional locally CAT(0)-manifolds with no Riemannian smoothings*, Duke Math. J. 161 (2012), 1--28, arXiv:1002.4235, end with: "Can one construct examples of smooth, locally CAT(-1)-manifolds `M^n` with the property that `d^infty M~` is homeomorphic to `S^(n-1)`, but which do not support any Riemannian metric of nonpositive
sectional curvature?" For closed manifolds the answer is yes exactly for `n >= 4`. In dimension at most 3 there is no such closed manifold: by geometrization a closed aspherical 3-manifold with hyperbolic group is hyperbolic, and for `n <= 2` this follows from the classification of surfaces.

**What was known for `n >= 5`.** Closed locally CAT(-1) manifolds that are not homotopy equivalent to a closed Riemannian manifold of negative curvature come from strict hyperbolization (Section 2 of the paper of 2012). For some of them the boundary at infinity is not a sphere. Others, of dimension `4k >= 8`, have a sphere at infinity, but are not homotopy equivalent to any closed smooth manifold
(A. Bartels, W. Lueck and S. Weinberger, arXiv:0911.3725, Example 5.2). So all three conditions together, smooth, a sphere at infinity and no Riemannian metric, are what is new here.

**Credit.** That a group with a fixed point on every Hadamard manifold obstructs such metrics is due to Gromov and to H. Izeki and S. Nayatani, and its use for closed aspherical manifolds is in I. Belegradek, *Topology of open nonpositively curved manifolds*, arXiv:1306.1256. The new part is the metric, that is `triangle-complexes-in-closed-cat-minus-one-manifolds`.

**Searched** on 2026-12-16: this graph, and the web and arXiv by web search, for smooth locally CAT(-1) manifolds with a sphere at infinity and no Riemannian metric, for texts that mention the paper of 2012, and for closed locally CAT(-1) manifolds that contain a given 2-complex. We found no earlier answer. MathSciNet and Google Scholar were not searched.
