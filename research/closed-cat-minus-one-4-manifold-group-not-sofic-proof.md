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
---

By `torsion-free-nonsofic-hyperbolic-group` (Sandhu and Thom, Theorem A) there is a finite connected complex `K` of hyperbolic triangles
with a locally CAT(-1) metric whose fundamental group is not sofic. By `two-complex-cat-minus-one-closed-4-manifold-retract` there is a
closed PL 4-manifold `P` with a piecewise hyperbolic metric of curvature `<= -1` and a retract homeomorphic to `K`. So `pi_1(K)` is a
subgroup of `pi_1(P)`. Subgroups of sofic groups are sofic (`elek-szabo-sofic-permanence`), so `pi_1(P)` is not sofic. Residually finite
groups are sofic, so it is not residually finite.
