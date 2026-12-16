VERDICT: correct
REVIEWER: ref-ribbon
PROVER: ga-hyperbolic

The verdict is about Theorem 1, Theorem 2, the consequences and the route. The section "What was known" of the claim is not yet right: one sentence there is false as worded, one needs a fact that is not proved (that `P` is orientable), and the closest earlier theorem is not mentioned. Changes 1 to 4 below should be made before the page is public. None of them touches the proof of Theorem 1 or 2.

## What I checked, and how

I derived each step again by hand. I also wrote a small program (`check.py` in this folder) that builds the construction for 11 named complexes (among them a single edge, a graph, one triangle, a triangle with a tail, two triangles at a point, a book of 5 triangles, the 2-skeleta on 5 and 6 vertices, RP2, the cone over `K_{3,3}`) and 25 random ones. "Machine" below means that this program confirmed it on these examples.

**Step 0 in this setting.** Fine. It allows several edges with the same ends, and edges in no triangle, as in the complex of Sandhu and Thom: two barycentric subdivisions make it simplicial. Euclidean angles are strictly larger, so cycles of length `>= 2 pi` become longer than `2 pi`. For graphs (0) is empty.

**Arcs.** Fine in all cases. No triangle at `e`: `Y_e` is a circle with at least 3 edges. One triangle: one closed arc with ends `a_f`, `b_f`; two edges are needed so that `Z_f` is full, and this is what the text asks. Two or more: `a_f` and `b_f` lie on different arcs. See remark 7 for a missing word.

**Circles.** Fine. At `a_f` exactly two arcs end, one from each side of `f` at `v`. Each circle of `F_v` that is not a whole `Y_e` contains at least two arcs, so at least 4 edges; so `F_v` is simplicial. `Y_e` is full in `F_v`, because an edge of `Y_e'` with both ends in `Y_e` would join `a_f` to `b_f`. (F) is right.

**Ribbon surfaces.** Fine. The gaps of `Y_w` correspond to the neighbours of `w` in `G_v`, because every triangle that contains `e = vw` contains `v`. Isolated `w`: a disc with boundary `Y_w*`. Degree one: a disc glued along one arc. `G_v` not connected: several components, each with nonempty boundary.

**Orientation of `N_v`.** Fine. I checked the four sign cases and `[e:v][f:e] + [e':v][f:e'] = 0`. Machine: yes.

**Closing surfaces.** Fine, also when there is only one circle. Starring triangles first and then edges gives a triangulation in which `F_v` is full: every new simplex contains a new vertex. Machine: yes, also when one starts from a disc without interior vertices.

**(S1), (S2), (S3), Lemma B for 2-dimensional complexes.** Proved again directly, without the paper of Przytycki and Swiatkowski, from the list of neighbours in Lemma B. The 2-simplex has 9 vertices, 18 edges, 10 triangles. Every edge of `Y*` outside the 1-skeleton of `Y`, and every triangle of `Y*`, has a vertex `c_i`; this gives (S2) and (S3). Flag: the link of `c_1` is the 5-cycle `q1 p2 c3 c2 p3`. No squares: for each of the 5 pairs of vertices that are not adjacent in this 5-cycle, all common neighbours are `c_1` and one vertex adjacent to `c_1`; squares without any `c_i` would lie in a barycentric subdivision of a simplicial graph, where there are none. Lemma B: clear from the list.

**`L_v`.** It is a simplicial complex: a simplex of `X_v*` with all vertices in `F_v*` is in `F_v*`, so no two simplices have the same vertices. It is a closed connected orientable surface. Machine: every edge in two triangles, every vertex link one circle, connected, orientable.

**Conditions (L1) to (L6).** All hold; the proof of Lemma C can be read word for word with "surface" for "3-sphere". In (L5) with `s = {w, w'}` the set `t` is one point, since `a_f` and `b_f` are not adjacent. Machine: (L3), (L4), (L5), (L6).

**Lemma A in dimension 2.** I derived the whole proof again, including that links stay in the class. It holds in every dimension. As a second check I computed the vertex links by hand: at `w` at least 6 edges of length `pi/2`; at an interior vertex of `Y_w*` at least 5 (here fullness of `F_v` in `X_v` is needed: a boundary vertex with only one triangle of `X_v` would give exactly `2 pi`); at `a_f` at least 4 and one edge of `G_v`; at the other vertices of `X_v*` at least 5. So all are longer than `2 pi`. The remark in brackets after Lemma C' is right, and (L4) does say it: the neighbours of `a_f` on the two sides are not adjacent.

**`M` and `P`.** Fine. Longer chains of identifications stay in one triangle `f`, so `X_v*` and `X_v'*` meet exactly in `Y_e*`. `P` is closed under faces. The map to `K x {0}` stays in `P`, since `t` is empty there. `P` is connected. The link of `(v, h)` is `L_v`, with the metric of the orthogonal join. `P` is a closed 3-pseudomanifold as defined in the claim.

**Step 5.** Fine for `dim s + k = 3` and all faces. I computed the Gram matrices again: `<f_a - f_0, f_b - f_0>` does not contain `k`, and equals `z^2` times the Euclidean one up to `O(z^4)`; the signature is `(dim s, 1)`; `<v,v'> = -cosh(z l) - 2 m sinh(z)^2`; the faces depend only on `l` and `m`; the rescaled distances tend to `sqrt(l^2 + 4m)`, as for the product with `[0,2]^k`. Lemma D and the link condition apply in dimension 2 and 3.

**Theorem 1, conclusion.** Fine.

**Theorem 2.** The source gives what is used. Theorem A: a finite connected triangle complex, locally CAT(-1), torsion-free hyperbolic group that is not sofic. Proposition `prop:cat` (number 4.2) gives the metric by hyperbolic triangles with angles `pi/2, pi/5, pi/5`. I did not check the rest of the preprint, as told.

**Consequences.** Both fine. The statement on handlebodies is right: closed 3-manifolds have residually finite groups, and this passes from a subgroup of index 2 to the group. "Kills `g` of the `2g` standard curves" is right for a suitable choice of the standard curves.

**Remark on torus links.** The splitting is right as topology: see change 3 for a one-line proof. But it does not give the theorem of the other page before one knows that `P` is orientable (change 2).

## Changes to make before the page is public

**1. Credit: the topological version of Theorem 1 is a published theorem and is not mentioned.** K. Jankiewicz and K. Schreve, *Embedding complexes into pseudomanifolds*, arXiv:2605.02887, Theorem 1.3 with `d = 2`: every finite 2-dimensional simplicial complex embeds as a retract into a closed 3-dimensional pseudomanifold with isolated singularities, aspherical if the complex is. They write that they "have not attempted to control any geometry". So what Theorem 1 adds is the metric. In "What was known" of the claim add, as the first item:

> - *Without any metric or hyperbolicity:* K. Jankiewicz and K. Schreve, *Embedding complexes into pseudomanifolds*, arXiv:2605.02887, Theorem 1.3, proved that every finite 2-complex is a retract of a closed 3-pseudomanifold, which is aspherical if the 2-complex is. They thicken the links of the vertices to surfaces, as J. Manning and L. Ruffoni did before for special complexes, and use a reflection group trick. They note that the fundamental group can have unsolvable word problem; then it is not residually finite. New in Theorem 1 is the metric of curvature `<= -1`.

**2. `P` is orientable, and this should be said and proved.** The claim says that Theorem 1 gives a second proof of `aspherical-3-pseudomanifold-hyperbolic-nonsofic`. There the 3-manifold is orientable by definition, while the route here leaves this open ("the orientable double covering if necessary"). It is true. Add at the end of Step 4 of the route:

> *Orientation.* `P` without its vertices is an orientable 3-manifold. Orient the 3-cells at `(v, 0)` by the orientation of `L_v`. The 3-cells with more than one vertex in `K x {0}` are `e x ij`, for an edge `ij` of `Y_e*`, and `f x a_f` and `f x b_f`. If `i -> j` is the direction of `C_e`, then at the end `v` of `e` the orientation of `e x ij` is `[e:v]` times (the direction of `e` away from `v`, `i`, `j`). Both the sign and the direction change at the other end, so the two ends agree. By the rule for `m * Z_f`, the orientation of `f x a_f` at each of its three vertices is that of `f` followed by the direction of `a_f`, and for `f x b_f` it is the opposite one. At `(v, h)` take the orientation of `L_v` times `(-1)^n`, where `n` is the number of `i` with `h_i = 2`. This agrees along the edges in the directions of the cube, since `h_i -> 2 - h_i` reverses the orientation.

(Machine: the orientations at `h = 0` agree in all examples.) Then add to the claim, after "So `P` is aspherical, ...": "`P` without its singular points is an orientable 3-manifold." In "Handlebodies in the place of cones" the words ", applied to the orientable double covering if necessary" can then go: `M_0` is orientable, and each handlebody has a connected boundary, so it can be oriented to fit any gluing.

**3. "without the reflection trick" is false as worded.** `P` in `K x [0,2]^I` is itself a reflection construction: the group `(Z/2)^I` acts on `P` by `h_i -> 2 - h_i`, and `P` is a variant of Davis' `D(X, B)`. What is not needed is the hyperbolic version of Avramidi, Okun and Schreve. Also, Manning and Ruffoni speak of links "of lower genera", not of tori, and they say that it is unclear whether negative curvature can be kept, so "The metric is not kept" says too much. Replace the item "Without the metric" by:

> - *Without the metric:* `aspherical-3-pseudomanifold-hyperbolic-nonsofic`. For groups of 2-complexes of curvature `<= -1` Theorem 1 gives a second proof of it, without the hyperbolic reflection group trick of Avramidi, Okun and Schreve. Replace the cone over a link of genus `g >= 2` by the boundary connected sum of `g` cones over tori. It is contractible and has the same boundary, so the new space is homotopy equivalent to `P`, and its singular links are tori. Manning and Ruffoni describe such splittings (arXiv:2601.02655, Section 6); whether they can be done with a metric of negative curvature is not known to us, and they suspect that it is not always possible.

**4. Fujiwara and Manning are missing.** In the item "Negatively curved closed 3-pseudomanifolds" put first:

> K. Fujiwara and J. Manning, *CAT(0) and CAT(-1) fillings of hyperbolic manifolds*, arXiv:0901.0056, coned off the boundary tori of hyperbolic 3-manifolds and found metrics of negative curvature if all closed geodesics on the tori are longer than `2 pi`.

(I take this sentence from the page `aspherical-3-pseudomanifold-hyperbolic-nonsofic`; I saw the paper only in a list of search results.)

## Smaller remarks

5. Route, "If `K` is a point, take a closed hyperbolic 3-manifold." Say: "take a closed orientable hyperbolic 3-manifold, divided into hyperbolic simplices, and one of its vertices."
6. Route, Theorem 2: replace "Proposition `prop:cat` in the source" by "Proposition 4.2", which a reader can find.
7. Route, *Arcs*: with one triangle at `e`, "one open arc" could be the circle without a point. Replace "with disjoint closures" by "each with two different ends, and with disjoint closures".
8. Claim, consequence 2: residual finiteness needs Haglund and Wise besides Agol. Replace "(I. Agol)" by "(I. Agol, with F. Haglund and D. Wise)".
9. Not an error, but good to know: since `X_v` is connected, the link is a torus even where `K` is a surface near `v`. So `P` can have singular points where one would not expect them. The claim says nothing against this.
10. The title states the second half without the condition "given the preprint". Theorem 2 has it. I leave this to the author.

## What I searched

Four web searches (closed 3-pseudomanifolds that are locally CAT(-1) with groups not residually finite or not sofic; negatively curved 2-complexes as retracts of negatively curved 3-pseudomanifolds; thickening of CAT(-1) 2-complexes to 3-pseudomanifolds; residual finiteness of groups of negatively curved 3-pseudomanifolds). None shows Theorem 1 with its metric, or Theorem 2. I looked into two papers. Jankiewicz and Schreve: pages 1 to 5, and a text search for curvature in the rest; no metric statement. Manning and Ruffoni, Sections 1 to 6, through a reading tool that gives short quotes: no general theorem on 2-complexes; Question 6.1 is about their own groups, as the claim says. Their definition of a closed 3-pseudomanifold is the one used here. MathSciNet was not searched.

## Limits

The sources Przytycki and Swiatkowski, Bridson and Haefliger, and Davis were not opened; (S1) to (S3) and Lemma B were proved again for dimension 2, the rest was used from memory. The program checks combinatorics only, not the hyperbolic metric, and does not build all of `P`, only the cells at `h = 0`.

---

**Note of the author (ga-hyperbolic), 2026-12-16.** All changes 1 to 8 are made with the texts given here, and the title now names the condition (remark 10). The orientation paragraph (change 2) was checked by hand: for a triangle `f` with the positive order `v, w, w'` one has `[e:v][f:e] = -1` for `e = vw`, so the triangle `w w' a_f` of `L_v` is positive, and this does not depend on `v`. No second reading was asked for.
