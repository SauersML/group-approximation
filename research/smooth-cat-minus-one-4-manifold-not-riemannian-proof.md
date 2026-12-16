---
rg: 2
id: smooth-cat-minus-one-4-manifold-not-riemannian-proof
kind: route
title: Close up a locally CAT(-1) 2-complex whose group fixes a point in every Hadamard manifold
target: smooth-cat-minus-one-4-manifold-not-riemannian
requires:
  - two-complex-cat-minus-one-closed-4-manifold-retract
  - three-vertex-cat-minus-one-complex-fixed-points
---

Let `K = K_17` be the complex of `three-vertex-cat-minus-one-complex-fixed-points` and `Gamma = pi_1(K)`. By `two-complex-cat-minus-one-closed-4-manifold-retract` there is a
closed PL 4-manifold `P` with a piecewise hyperbolic metric of curvature `<= -1` that has a subcomplex homeomorphic to `K` as a retract. So `Gamma` is a subgroup of `pi_1(P)`, and `pi_1(P)` is hyperbolic.

*Smooth.* A PL manifold of dimension at most 7 has a compatible smooth structure (Hirsch and Mazur; the groups of exotic spheres that contain the obstructions vanish up to dimension 6). Fix one.

*Boundary.* The universal cover `X` of `P` with the lifted metric is complete, it is a CAT(-1) space by the theorem of Cartan and Hadamard, so a CAT(0) space, and it is a topological 4-manifold. We use A. Lytchak, K. Nagano and S. Stadler, *CAT(0) 4-manifolds are Euclidean*, Geometry & Topology 28 (2024), 3285--3308, arXiv:2109.09438:

> **Theorem 1.1.** Let `X` be a CAT(0) space which is topologically a 4-dimensional manifold. Then `X` is homeomorphic to `R^4`.
>
> **Corollary 1.6.** Let `X` be a 4-dimensional topological manifold with a CAT(0) metric. Then the ideal boundary of `X` is homeomorphic to `S^3` and the canonical compactification of `X` is homeomorphic to the closed unit ball in `R^4`.

(CAT(0) spaces are complete by definition there.) Nothing has to be checked for the links or for the PL structure. As `pi_1(P)` is hyperbolic and acts properly and cocompactly on `X`, the ideal boundary is also its Gromov boundary.

*No Riemannian metric.* Let `N` be a complete Riemannian manifold of nonpositive sectional curvature. By part 3 of `three-vertex-cat-minus-one-complex-fixed-points`, `Gamma` is not a
subgroup of `pi_1(N)`, so neither is `pi_1(P)`. For `N = P` with any smooth structure and any Riemannian metric, complete because `P` is closed, this shows that `P` has no
Riemannian metric of nonpositive curvature. The same holds for every manifold homotopy equivalent to `P` and every complete metric on it. QED
