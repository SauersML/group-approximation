---
rg: 2
id: sandhu-thom-groups-not-nonpositive-riemannian-proof
kind: route
title: The links of the complex of the free factor have first eigenvalue above 1/2, so averaging over neighbours gives a fixed point
target: sandhu-thom-groups-not-nonpositive-riemannian
requires:
  - sandhu-thom-groups-contain-kazhdan-free-factors
  - three-vertex-cat-minus-one-complex-fixed-points
---

`H` is the fundamental group of a finite locally CAT(-1) triangle complex `K'`. Part 2 of the route `sandhu-thom-groups-contain-kazhdan-free-factors-proof` shows that its universal cover is a
simplicial complex, and that with the stated probability all vertex links are connected with smallest positive eigenvalue of the normalized Laplacian above `1/2`. That eigenvalue is the number `lambda` in
Step 2 of `three-vertex-cat-minus-one-complex-fixed-points-pf`. There are finitely many links up to isomorphism, so one constant above `1/2` serves for all.

Step 3 of that route uses only a free cocompact action on a connected simplicial complex of dimension 2 whose links are connected with `lambda` above a constant larger than `1/2`; the weight
`m(xy)` is the number of triangles that contain `xy`. (This is the theorem of Izeki and Nayatani quoted there.) So every isometric action of `H` on a Hadamard manifold has a fixed point. The fundamental
group of a complete Riemannian manifold of nonpositive curvature acts freely on a Hadamard manifold, and `H` is not trivial, so `H` is not a subgroup of it. `G` contains `H`. QED
