---
rg: 2
id: neighbours-on-circles-are-zigzag-weights
kind: claim
title: Triangulations in which the neighbours of every vertex lie on a circle are the same as positive weights on zigzags
---
**The question.** In the triangular lattice, and also in the regular tetrahedron, octahedron and icosahedron, the neighbours of every vertex lie on one circle. Which other triangulations can be drawn like this, and is the drawing unique up to Moebius maps?

**Setting.** `S` is the sphere or the plane with a locally finite triangulation `T` (a simplicial complex; every vertex `v` has a finite degree `d(v) >= 3`). A *circle drawing* of `T` is a map `z` from the vertices to the Riemann sphere such that for every vertex `v` the neighbours of `v` go to different points of one circle `C_v` that does not contain `z(v)`, and their cyclic order around `v` is their cyclic order on `C_v`, in the same sense for all `v` if we move `z(v)` to `∞` by a Moebius map that preserves the orientation. Nothing is asked about crossings. Moebius maps may reverse the orientation on this page.

A *corner* is a pair `(v; Δ)` of a triangle `Δ` and one of its vertices. If two triangles `abc` and `abd` share the edge `ab`, we link the corner `(a; abc)` with `(b; abd)`, and `(b; abc)` with `(a; abd)`. Every corner is linked to two corners. The classes are the *zigzags* of `T`: walks along edges that turn left and right in turns.

**Theorem 1 (the rule).** Circle drawings of `T` up to Moebius maps correspond one to one to functions that give every zigzag a positive number (an angle) such that at every vertex the angles of all its corners add up to `2π`.

So a non-linear question about circles becomes a system of linear equations, one for each vertex, for positive unknowns, one for each zigzag.

**Theorem 2 (the plane, all degrees 6).** For the triangular lattice the circle drawings form a family with exactly five parameters: for a fixed vertex `v`, every point `z(v)` with six points in cyclic order on a circle not containing it extends to exactly one circle drawing. The regular lattice is not the only one without crossings. Let `ω = e^{2πi/3}`, let `P` be a complex number with `|P - 1| = 1` and `√3 < |P| <= 2`, and let `L = P·Z[ω]`. Then the points

`L ∪ (1 + L) ∪ (ω + L) ∪ (ω² + L)`

are the vertices of a triangulation of the plane by straight triangles with six triangles at every vertex, and the six neighbours of every point lie on a circle of radius `1`. For `P = 2` this is the triangular lattice. For different `P` with `Im P >= 0` the drawings are not Moebius equivalent.

![Three triangulations of the plane from the family, each with two marked points and the circles through their six neighbours](artifacts/op-rings/six-neighbours-on-a-circle.svg)

*Three members of the family: `P = 2`, the triangular lattice, then `|P| = 1.95` and `|P| = 1.83`. In each of them two points (white) are marked, with the circle through their six neighbours. Both circles have radius `1`. The red point stays the centre of its circle, the blue one moves away from it.*

**Theorem 3 (polyhedra).** Let `Q` be a convex polyhedron with triangular faces and with all corners on a sphere, such that the neighbours of every corner lie in one plane.

1. If a corner has degree `3`, then `Q` is a tetrahedron. If a corner has degree `4`, then `Q` has the type of the octahedron.
2. If `Q` has the type of the icosahedron, then it is the image of the regular icosahedron under a Moebius map of the sphere.
3. For every `n >= 5` there is, up to Moebius maps, exactly one such `Q` with the type of the antiprism over an `n`-gon with a pyramid on each of its two `n`-gons. For `n = 5` this is the icosahedron.

**Theorem 4 (no single defect).** Let `T` have a circle drawing. If all vertices at distance `1` and `2` from a vertex `v` have degree `6` and `d(v) >= 5`, then `d(v) = 6`. So in a triangular lattice with one single vertex of another degree, and on a geodesic dome whose twelve vertices of degree `5` have mutual distances at least `3`, there is no circle drawing.

**Known before.** The four regular cases are classical. Similar rules, with an angle for every train track, are known for rhombic embeddings of quad-graphs (Kenyon and Schlenker, https://arxiv.org/abs/math-ph/0305057) and for isoradial immersions (Boutillier, Cimasoni and de Tilière, https://arxiv.org/abs/1912.10297). Hexagonal circle patterns, in which only some of the vertices of the triangular lattice are centres of circles, were studied by Bobenko, Hoffmann and Suris (https://arxiv.org/abs/math/0104244) and by Bobenko and Hoffmann (https://arxiv.org/abs/math/0109018). For the condition at every vertex we found nothing (five web searches on 2026-12-16, read as excerpts; no search in books on polyhedra).

**What stays open.** Which triangulations of the sphere satisfy the condition; Theorem 1 makes this a question about positive solutions of a finite linear system. Whether there are convex polyhedra with this property other than the ones in Theorem 3. Which of the drawings in the five-parameter family become, after a suitable Moebius map, triangulations by straight triangles without crossings. For the regular triangulations with `q >= 7` triangles at every vertex equal angles `2π/q` are a solution; whether there are others is not decided here.
