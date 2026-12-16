---
rg: 2
id: triangle-complexes-in-closed-cat-minus-one-manifolds
kind: claim
title: "In every dimension n >= 4 a 3-colored complex of hyperbolic triangles with angles pi/4 and no short link cycles sits, with its own metric and locally convex, in a closed smooth locally CAT(-1) n-manifold with a sphere at infinity"
distinct_from:
  two-complex-cat-minus-one-closed-4-manifold-retract: that takes 2-complexes with arbitrary hyperbolic cells, works in dimension 4 only and changes the metric of the complex; this takes a special kind of triangle complex, works in every dimension from 4 on and keeps the metric
  hyperbolic-reflection-group-trick: that closes up any compact aspherical manifold with hyperbolic group and keeps the group hyperbolic, without a metric; this gives a locally CAT(-1) metric
---

Let `K` be a finite connected simplicial complex of dimension 2 such that

- every vertex and every edge lies in a triangle;
- the vertices have colors `0, 1, 2`, and adjacent vertices have different colors;
- no vertex link has a cycle with fewer than 8 edges.

Give every triangle the metric of the hyperbolic triangle with three angles `pi/4`. Then `K` is locally CAT(-1).

**Theorem.** For every `n >= 4` there is a closed smooth `n`-manifold `P` with the following properties.

1. `P` has a piecewise hyperbolic metric of curvature `<= -1`, and all links are PL spheres. So `P` is locally CAT(-1) and `pi_1(P)` is word-hyperbolic.
2. `P` contains `K`, with its metric, as a locally convex subcomplex. So `pi_1(K)` is a quasiconvex subgroup of `pi_1(P)`.
3. The universal cover of `P` is homeomorphic to `R^n`, and its boundary at infinity is homeomorphic to `S^(n-1)`.

Route: `triangle-complexes-in-closed-cat-minus-one-manifolds-pf`.

**Status** (2026-12-16): two AI agents of the same project as the author, who did not write it, the second without knowing of the first, each read the proof in full and derived it again; after small repairs, each read again by the one who had asked for it, both say "correct". Small programs tested part of the combinatorics in dimensions 4 and 5. No human expert has reviewed it, and it is not formalized.

**The idea.** Thicken `K` to an `n`-manifold and take the double. Cut it into chambers, and replace every chamber by copies of one and the same compact hyperbolic manifold with corners `X`. This `X` comes from an arithmetic lattice over `Z[sqrt 2]`. It contains one undistorted
hyperbolic triangle with angles `pi/4`, and it has `n + 1` families of walls, one for each side of the triangle and `n - 2` more. Walls of two of the first three families, if they meet, do so at the angle `pi/4` or `3 pi/4`, all others at right angles. Near `K` the copies of `X` are glued around the triangles of `K`: all copies that belong to a triangle share their hyperbolic triangle. So `K` survives with its metric. Away from `K` the copies of `X` are arranged along surfaces in which many triangles meet at every vertex.

**Why this needs more than strict hyperbolization.** The hyperbolization of Charney and Davis replaces every cell, so it changes `K` and its group. For suitable pieces the groups it gives for closed manifolds are virtually compact special (J.-F. Lafont and L. Ruffoni, arXiv:2206.03620). The group of `P` need not be:
`smooth-cat-minus-one-n-manifolds-not-riemannian` uses a `K` whose group fixes a point in every Hadamard manifold, and such an infinite group is not a subgroup of a virtually special one. For relative hyperbolization R. Charney and M. Davis, *Strict hyperbolization*, Topology 34 (1995), Section 2, ask that the given complex stay totally geodesic and that curvature `<= 0` be kept; they
write that they understand only a construction of this kind described by B. Hu. A relative form with curvature `<= -1` is not treated there.

**Credit.** The way `X` is made, from congruence conditions on the normal vectors of walls, is that of Charney and Davis for their hyperbolized cube, and goes back to J. Millson. What is different is that three families of walls meet at the angles `pi/4` and `3 pi/4` instead of `pi/2`. The list of cells that the pattern is made of is a relative barycentric subdivision, as in M. W. Davis, *The Geometry and Topology of Coxeter Groups*, Section 12.8.

**Related work.** J. Manning and L. Ruffoni, *Incubulable hyperbolic 3-pseudomanifold groups*, arXiv:2601.02655, put certain triangle complexes with links of large girth into closed negatively curved 3-pseudomanifolds, where the links of some points are surfaces of higher genus. They also thicken the complex and close it up with the help of mirrors.
What is locally convex there, up to isotopy, is a 3-dimensional thickening of the complex, a handlebody with parts of its boundary coned off, and not the complex itself; the metric is not piecewise hyperbolic. That is one dimension lower, and not in manifolds. We learned of it after this proof was written.

**What is not claimed.** `P` is not claimed to have a Riemannian metric of negative curvature; for some `K` it has none. The smooth structure is not claimed to be compatible with the hyperbolic polytopes. `K` is not claimed to be a retract of `P`.

## Attempts

*Right-angled pieces outside `K`.* The first plan was to use `X` only at the triangles of `K`, and to surround it by right-angled pieces, cut out by the walls perpendicular to the sides of the triangle. The piece next to the side with normal vector `v` is bounded by the walls with normal vectors `u = sqrt2 w + v`, where `w` is normal to a second side.
It breaks at the matching of faces: a wall `u` can meet the wall of another vector `v'` of the same family, and then `(u - v')/sqrt2` need not be in the lattice, or not in the right congruence class, so the face of `X` and the face of the next piece are cut differently. No choice of congruences repairs this, because each use loses a factor `sqrt2`. Separability of double
cosets of the wall stabilizers might. The proof avoids the problem by using copies of `X` everywhere.
