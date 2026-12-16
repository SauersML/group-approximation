---
rg: 2
id: two-complex-cat-minus-one-closed-4-manifold-retract
kind: claim
title: "Every finite piecewise hyperbolic 2-complex of curvature <= -1 is, up to homeomorphism, a retract of a closed 4-manifold with a piecewise hyperbolic metric of curvature <= -1"
distinct_from:
  hyperbolic-reflection-group-trick: that closes up any compact aspherical manifold with triangulated boundary and hyperbolic group and keeps the group hyperbolic, but gives no metric on the closed manifold; this starts from a 2-complex and gives a locally CAT(-1) metric in dimension 4
---

Let `K` be a finite connected cell complex of dimension at most 2, built from convex cells of the hyperbolic plane, with
curvature `<= -1` (that is, locally CAT(-1)). There is a closed PL 4-manifold `P` such that

1. `P` has a piecewise hyperbolic metric of curvature `<= -1`;
2. `P` contains a subcomplex homeomorphic to `K` that is a retract of `P`.

Consequently `P` is aspherical, `pi_1(P)` is torsion-free and word-hyperbolic, and `pi_1(K)` is a retract of `pi_1(P)`.

Route: `two-complex-cat-minus-one-closed-4-manifold-retract-pf`.

**What is not claimed.** The copy of `K` in `P` carries a different piecewise hyperbolic metric, and nothing is said about
its convexity. `P` is not claimed to have a Riemannian metric of negative curvature.

**Context and credit.**

- For curvature `<= 0` the corresponding theorem is known, for polyhedra of every dimension. M. W. Davis, *The Geometry and Topology of
  Coxeter Groups*, Section 12.8, starts from a complex `B` with a piecewise Euclidean metric that is a full subcomplex of a triangulated
  manifold `X`, and constructs a manifold `D(X, B)` with cells `simplex x cube` that retracts onto a copy of `B`. If `B` has curvature `<= 0`, so has
  `D(X, B)` (Theorem 12.8.1 (iii)); for `X` closed it is a closed manifold. The construction is credited there to L. Jones. See also B. Hu,
  C. R. Acad. Sci. Paris, Ser. I 342 (2006), 253--257, who restates his theorem of 1995, and R. Charney and M. W. Davis, *Strict
  hyperbolization*, Topology 34 (1995), 329--350.
- The manifold `P` here is a variant of `D(X, B)` in dimension 4. What is added is the strict version: the links are chosen so that they
  have no closed geodesic of length `<= 2 pi`, and then the cells can be made hyperbolic.
- Avramidi, Okun and Schreve close up any compact aspherical manifold with triangulated boundary and hyperbolic group, and keep the
  group hyperbolic, in every dimension (`hyperbolic-reflection-group-trick`). They give no metric on the result.
- The construction triangulates the complement of a handlebody in the 3-sphere without empty squares (Przytycki and Swiatkowski). Flag
  triangulations of spheres of dimension 4 or more always have empty squares, so the method does not extend directly to higher dimension. For a special kind of triangle complexes `triangle-complexes-in-closed-cat-minus-one-manifolds` does it in every dimension from 4 on by another method, and keeps the metric of the complex.

No text with this statement was found in searches on 2026-12-15.
