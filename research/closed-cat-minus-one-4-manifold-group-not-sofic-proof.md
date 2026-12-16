---
rg: 2
id: closed-cat-minus-one-4-manifold-group-not-sofic-proof
kind: route
title: Apply the closed 4-manifold construction to the triangle complex of Sandhu and Thom
target: closed-cat-minus-one-4-manifold-group-not-sofic
requires:
  - torsion-free-nonsofic-hyperbolic-group
  - two-complex-cat-minus-one-closed-4-manifold-retract
  - elek-szabo-sofic-permanence
  - sandhu-thom-groups-not-nonpositive-riemannian
  - sandhu-thom-groups-contain-kazhdan-free-factors
---

By `torsion-free-nonsofic-hyperbolic-group` (Sandhu and Thom, Theorem A) there is a finite connected complex `K` of hyperbolic triangles
with a locally CAT(-1) metric whose fundamental group is not sofic. By `two-complex-cat-minus-one-closed-4-manifold-retract` there is a
closed PL 4-manifold `P` with a piecewise hyperbolic metric of curvature `<= -1` and a retract homeomorphic to `K`. So `pi_1(K)` is a
subgroup of `pi_1(P)`. Subgroups of sofic groups are sofic (`elek-szabo-sofic-permanence`), so `pi_1(P)` is not sofic. Residually finite
groups are sofic, so it is not residually finite.

*The singular set.* `P` is a closed 4-manifold made of convex 4-dimensional cells of hyperbolic space. The interior of a 3-dimensional face lies in exactly two of them, glued along that face by an isometry. So the metric is
locally that of hyperbolic space outside the union of the faces of dimension at most 2.

*It cannot always be removed.* Take `K` from a generic choice in the construction of Sandhu and Thom; its group is not sofic for every choice, by `sandhu-thom-groups-contain-kazhdan-free-factors`, part 1. For almost every choice that group is not a subgroup of the fundamental group of any complete Riemannian manifold of nonpositive curvature, by
`sandhu-thom-groups-not-nonpositive-riemannian`. So no manifold homotopy equivalent to `P` has a complete metric of that kind.
