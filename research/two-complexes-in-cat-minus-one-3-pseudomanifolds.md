---
rg: 2
id: two-complexes-in-cat-minus-one-3-pseudomanifolds
kind: claim
title: "Every finite piecewise hyperbolic 2-complex of curvature <= -1 is, up to homeomorphism, a retract of a closed 3-pseudomanifold with a piecewise hyperbolic metric of curvature <= -1; so, given the preprint of Sandhu and Thom, the group of a negatively curved closed 3-pseudomanifold need not be sofic or residually finite"
distinct_from:
  two-complex-cat-minus-one-closed-4-manifold-retract: that is the same statement for closed 4-manifolds; here the dimension is 3, where some vertex links must be surfaces of higher genus
  aspherical-3-pseudomanifold-hyperbolic-nonsofic: that takes every finite aspherical 2-complex with torsion-free hyperbolic group and has torus links, but gives no metric; this needs a 2-complex of curvature <= -1 and gives a polyhedral metric of curvature <= -1
  piecewise-hyperbolic-3-pseudomanifold-not-cubulable: that takes special triangle complexes, keeps their metric and makes them locally convex; this takes all 2-complexes of curvature <= -1 and gives a retraction, but changes the metric
---

A *closed 3-pseudomanifold* is a finite connected 3-dimensional polyhedral complex in which the link of every vertex is a connected closed orientable surface, of any genus. *Piecewise hyperbolic* means that the cells are compact convex hyperbolic polyhedra, glued by isometries of their faces.
Curvature `<= -1` means locally CAT(-1).

**Theorem 1.** Let `K` be a finite connected cell complex of dimension at most 2, made of convex cells of the hyperbolic plane, of curvature `<= -1`. There is a closed 3-pseudomanifold `P` such that

1. `P` has a piecewise hyperbolic metric of curvature `<= -1`;
2. `P` contains a subcomplex homeomorphic to `K` that is a retract of `P`.

So `P` is aspherical, `pi_1(P)` is torsion-free and word-hyperbolic, and `pi_1(K)` is a retract of `pi_1(P)`. `P` without its singular points is an orientable 3-manifold.

**Theorem 2** (given the preprint of H. Sandhu and A. Thom, arXiv:2610.24836). There is a closed 3-pseudomanifold with a piecewise hyperbolic metric of curvature `<= -1` whose fundamental group is not sofic. In particular this group is not residually finite.

Route: `two-complexes-in-cat-minus-one-3-pseudomanifolds-pf`.

**In words.** Take a compact 3-manifold with boundary and close every boundary surface by a cone. The result can carry a metric of negative curvature, made of hyperbolic polyhedra, and still have a group that no finite pictures can imitate, not even approximately. If one closes the same boundary surfaces by solid handlebodies instead, in any way, the result is a closed 3-manifold, and its group is residually finite. A handlebody of genus `g` kills `g` of the `2g` standard curves of a surface; a cone kills them all.

**Consequences of Theorem 2.** Let `P` be as in Theorem 2.

- Some closed curve in `P` that is not contractible lifts to a closed curve in every finite covering of `P`.
- `pi_1(P)` acts properly and cocompactly on no CAT(0) cube complex, since hyperbolic groups with such an action are residually finite (I. Agol, with F. Haglund and D. Wise).

**What was known.**

- *Without any metric or hyperbolicity:* K. Jankiewicz and K. Schreve, *Embedding complexes into pseudomanifolds*, arXiv:2605.02887, Theorem 1.3, proved that every finite 2-complex is a retract of a closed 3-pseudomanifold, which is aspherical if the 2-complex is. They thicken the links of the vertices to surfaces, as J. Manning and L. Ruffoni did before for special complexes, and use a reflection group trick. They note that the fundamental group can have unsolvable word problem; then it is not residually finite. New in Theorem 1 is the metric of curvature `<= -1`.
- *In dimension 4:* `two-complex-cat-minus-one-closed-4-manifold-retract` and `closed-cat-minus-one-4-manifold-group-not-sofic`. The proof here is that proof one dimension lower. It gets shorter: a surface with boundary is closed by a sphere with holes, and nothing has to be embedded in a 3-sphere.
- *Hyperbolic, without the metric:* `aspherical-3-pseudomanifold-hyperbolic-nonsofic`. For groups of 2-complexes of curvature `<= -1` Theorem 1 gives a second proof of it, without the hyperbolic reflection group trick of Avramidi, Okun and Schreve. Replace the cone over a link of genus `g >= 2` by the boundary connected sum of `g` cones over tori. It is contractible and has the same boundary, so the new space is homotopy equivalent to `P`, and its singular links are tori. Manning and Ruffoni describe such splittings (arXiv:2601.02655, Section 6); whether they can be done with a metric of negative curvature is not known to us, and they suspect that it is not always possible.
- *Curvature `<= 0`:* the construction of a space with cells `simplex x cube` that retracts onto a given complex is due to L. Jones; see M. W. Davis, *The Geometry and Topology of Coxeter Groups*, Section 12.8, and B. Hu, C. R. Acad. Sci. Paris, Ser. I 342 (2006), 253--257.
- *Negatively curved closed 3-pseudomanifolds:* K. Fujiwara and J. Manning, *CAT(0) and CAT(-1) fillings of hyperbolic manifolds*, arXiv:0901.0056, coned off the boundary tori of hyperbolic 3-manifolds and found metrics of negative curvature if all closed geodesics on the tori are longer than `2 pi`. J. Manning and L. Ruffoni, *Incubulable hyperbolic 3-pseudomanifold groups*, arXiv:2601.02655, made some whose groups act properly on no CAT(0) cube complex. They ask in Section 6 whether the groups of *their* spaces are residually finite. This stays open; Theorem 2 is about other spaces.

**What is not claimed.** The copy of `K` in `P` has a different metric, and nothing is said about its convexity. Nothing is said about the genus of the links. `P` without its singular points is not claimed to be a hyperbolic 3-manifold with totally geodesic boundary. Theorem 1 needs a metric of curvature `<= -1` on `K`; whether every torsion-free hyperbolic group with a finite aspherical 2-complex is the group of such a `K` is not known to us.

**Status** (2026-12-16): another AI agent of the same project, who did not write it, derived every step again and says "correct". A program of that agent built the link surfaces for 36 small complexes and confirmed the combinatorial conditions. The proof that `P` without its singular points is orientable, and most of the credits, are from that review; the author checked them. No human expert has reviewed it, and it is not formalized.

**Searched** on 2026-12-16: this graph, the list of titles of OpenAI's manuscripts, and the web by two web searches (closed 3-pseudomanifolds of negative curvature with groups that are not residually finite or not sofic; triangle complexes in spaces of negative curvature), of which we saw excerpts only; the referee made four more. They showed no paper with Theorem 1 with its metric, or with Theorem 2. We found no earlier answer. MathSciNet was not searched.
