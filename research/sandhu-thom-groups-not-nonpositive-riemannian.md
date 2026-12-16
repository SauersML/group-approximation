---
rg: 2
id: sandhu-thom-groups-not-nonpositive-riemannian
kind: claim
title: "For almost every choice of the bijections, the nonsofic hyperbolic group of Sandhu and Thom is not a subgroup of the group of any complete Riemannian manifold of nonpositive curvature"
distinct_from:
  sandhu-thom-groups-contain-kazhdan-free-factors: that gives the free factor and the eigenvalues of its links; this draws the consequence for actions on Hadamard manifolds
  smooth-cat-minus-one-4-manifold-not-riemannian: that is about a closed 4-manifold made from a small explicit complex; this is about the groups of Sandhu and Thom
---

Let `G` be the group of Sandhu and Thom, arXiv:2610.24836, and `H` its nonsofic free factor from `sandhu-thom-groups-contain-kazhdan-free-factors`. If the bijections of the construction are
chosen independently and uniformly at random, then with probability more than `1 - 10^(-10^20)` every action of `H` by isometries on a Hadamard manifold, of any dimension, has a fixed point. In
that case neither `H` nor `G`, nor any group that contains `H`, is a subgroup of the fundamental group of a complete Riemannian manifold of nonpositive sectional curvature.

**Meaning.** It is open whether the group of a closed negatively curved Riemannian manifold is always residually finite (`closed-negatively-curved-manifold-group-not-rf`). The first idea is to
put a nonsofic hyperbolic group into such a group. This shows that the generic group of Sandhu and Thom cannot be used, although it is the group of a locally CAT(-1) complex. For
special choices of the bijections nothing is claimed.

**Limits.** "Almost every" means the stated probability on a finite set of choices. That `G` and `H` are not sofic, and that `H` is hyperbolic, is taken from the preprint of Sandhu and Thom; the fixed point
property itself does not use it.

Route: `sandhu-thom-groups-not-nonpositive-riemannian-proof`.
