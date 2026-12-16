---
rg: 2
id: two-complexes-in-cat-minus-one-3-pseudomanifolds-pf
kind: route
title: The construction of the closed 4-manifold one dimension lower, with pairs of points in the place of circles and spheres with holes in the place of complements of handlebodies
target: two-complexes-in-cat-minus-one-3-pseudomanifolds
requires:
  - two-complex-cat-minus-one-closed-4-manifold-retract
  - torsion-free-nonsofic-hyperbolic-group
---

We use the proof, not only the statement, of `two-complex-cat-minus-one-closed-4-manifold-retract`. It is in the route `two-complex-cat-minus-one-closed-4-manifold-retract-pf`; "Step" and "Lemma" refer to that text, and the conventions are the same. Its Steps 0, 1, 2 and 5 are about complexes of any dimension, or of dimension at most 3, and are used as they stand. Steps 3 and 4 are replaced by the following.

If `K` is a point, take a closed orientable hyperbolic 3-manifold, divided into hyperbolic simplices, and one of its vertices. From now on `K` has an edge. By Step 0 we may assume that `K` is a simplicial complex with Euclidean simplices such that, for every vertex `v`, the link `G_v` is a simplicial graph with edge lengths in `(0, pi)` in which every embedded cycle is longer than `2 pi`. The vertices of `G_v` are the vertices `w` adjacent to `v`, and the edges `ww'` of `G_v` are the triangles `vww'` of `K`.

## Step 3 in dimension 3: the link surfaces

*Pairs of points.* For each triangle `f` of `K` let `Z_f = {a_f, b_f}` be a pair of points.

*Arcs.* For each edge `e` of `K` take an oriented circle `C_e`, and in it one open arc for each triangle `f` that contains `e`, each with two different ends, and with disjoint closures. Let `Y_e` be the circle without these open arcs. Name the two ends of the arc of `f` by `a_f` and `b_f`: in the direction of `C_e` the arc runs from `a_f` to `b_f` if the incidence number `[f:e]` is 1, and from `b_f` to `a_f` if it is -1. (All simplices of `K` are oriented.) So `Y_e` is the whole circle if `e` lies in no triangle; otherwise it consists of as many closed arcs as there are triangles at `e`, and each `Z_f` lies in it. Divide `Y_e` into edges such that each arc has at least two edges, and at least three if `Y_e` is a circle. Then each `Z_f` is a full subcomplex of `Y_e`.

*Circles.* For each vertex `v` of `K` let `F_v` be the union of the `Y_e` over the edges `e` that contain `v`, glued along the `Z_f` over the triangles `f` that contain `v`. Each such `f` has exactly two edges at `v`. So `F_v` is a closed 1-manifold, not empty, and

(F) for distinct edges `e, e'` at `v` the intersection of `Y_e` and `Y_e'` is `Z_f` if `e` and `e'` are sides of a triangle `f`, and it is empty otherwise. Three different `Y_e` in `F_v` have no common point.

As the `Z_f` are full in the `Y_e`, `F_v` is a simplicial complex and each `Y_e` is full in it.

*Ribbon surfaces.* For a vertex `w` of `G_v` write `Y_w = Y_e` for `e = vw`, and for an edge `ww'` of `G_v` write `Z_ww' = Z_f` for `f = vww'`. Let `N_v` be the simplicial complex that consists of `G_v`, of `F_v` subdivided to `F_v*`, and of the joins

`w * t` for `t` in `Y_w*`,  and  `ww' * t` for `t` in `Z_ww'`.

Let `m` be the midpoint of an edge `ww'` of `G_v`. The path `m * Z_ww'` has the ends of a gap of `Y_w*`. So `Y_w*` and these paths, over all neighbours `w'` of `w`, form a circle. Let `B_w` be the cone from `w` over this circle, a disc. The discs `B_w` cover `N_v`. If `w, w'` are adjacent, then `B_w` and `B_w'` meet in the path `m * Z_ww'`; otherwise they are disjoint, by (F). So `N_v` is a union of discs, one for each vertex of `G_v`, glued along disjoint arcs in their boundaries, one for each edge. It is a compact surface with boundary `F_v*`, and each of its components has nonempty boundary.

It is orientable. Orient the disc `B_w`, `e = vw`, such that its boundary runs through `Y_w` in the direction of `C_e` if `[e:v] = 1`, and in the opposite direction if `[e:v] = -1`. Let `f` be a triangle with the edges `e, e'` at `v`. The boundary of `B_w` runs through `m * Z_f` from `a_f` to `b_f` if `[e:v][f:e] = 1`, and from `b_f` to `a_f` otherwise; the same holds for `B_w'` and `e'`. As `[e:v][f:e] + [e':v][f:e'] = 0`, the two directions are opposite, so the orientations agree.

*Closing up.* Let `X_v` be a 2-sphere with as many open discs removed as `F_v` has circles, triangulated such that its boundary is `F_v` and `F_v` is full in it. Such a triangulation exists: take any triangulation of `X_v` that extends the one of the boundary, and star the edges and triangles that are not in `F_v` but have all their vertices in `F_v`, triangles first. So each `Y_e`, for `e` containing `v`, is full in `X_v`. Glue such that the orientations match.

*Links.* Put `L_v = N_v + X_v*`, glued along `F_v*`. It is a simplicial complex: simplices of `X_v*` with all vertices in `F_v*` lie in `F_v*` by (S2). It is a closed orientable surface, and it is connected, since `X_v` is connected and meets every component of `N_v`. Give each simplex `s * t`, with `s` in `G_v` and `t` in `X_v*`, the metric of the orthogonal join of `s` and an all-right simplex.

**Lemma C'.** `L_v` is extra large.

*Proof.* This is the proof of Lemma C, word for word. Lemma A is about simplicial complexes of any dimension. (S1), (S2), (S3) and Lemma B hold for complexes of dimension at most 3, so for `X_v`. The conditions (L1) to (L6) were checked there from these facts, from (F), from the fact that `Y_w` and `Z_ww'` are full in `X_v`, and from the statement on cycles of `G_v`. QED

(In dimension 2 one sees what the lemma means: at a vertex `a_f` the link is a circle with one edge of `G_v` and otherwise edges of length `pi/2`. (L4) says that there are at least four of the latter.)

## Step 4 in dimension 3: the closed 3-pseudomanifold

Let `M` be the simplicial complex obtained from the disjoint union of the `X_v*`, over all vertices `v` of `K`, by identifying the two copies of `Y_e*` for every edge `e`. By (F) and (S2), `X_v*` and `X_v'*` meet in `Y_e*` if `e = vv'` is an edge and are disjoint otherwise. For a simplex `t` of `M` let `s(t)` be the set of vertices `v` with `t` in `X_v*`. By (F), it is a vertex, an edge, or the vertex set of a triangle of `K`. Regard `s(t)` as a closed simplex of `K`.

Let `I` be the vertex set of `M`, and let `P` be the set of all `(x, h)` in `K x [0,2]^I` such that `t = {i : 0 < h_i < 2}` is empty, or spans a simplex of `M` with `x` in `s(t)`.

- `P` is a subcomplex of `K x [0,2]^I`. Its cells are `s x (a face of the cube with free coordinates t)`, for `s` a face of `s(t)` or, if `t` is empty, any simplex of `K`. If `t'` is a face of `t`, then `s(t')` contains `s(t)`, so `P` is closed.
- `P` contains `K x {0}`, and `(x, h) -> (x, 0)` is a retraction of `P` onto it.
- `P` is connected: a coordinate `h_i` can be changed from 0 to 2 along an edge over any vertex `v` with `i` in `X_v*`, and `K x {h}` is connected.
- The vertices of `P` are the pairs `(v, h)` with `h` in `{0,2}^I`. The simplices of the link of `(v, h)` correspond to the pairs `(s, t)`, not both trivial, with `v` in `s`, and `s` in `s(t)` if `t` is not empty. Writing `s = v * s'`, this is the join `s' * t` with: `t` in `X_v*` if `s'` is empty, `t` in `Y_w*` if `s' = w`, `t` in `Z_ww'` if `s' = ww'`, and `s'` in `G_v` arbitrary if `t` is empty. So the link is `L_v`. With the product metric it is `L_v` with the metric of Step 3.

All links of vertices are closed surfaces, so every cell lies in a 3-dimensional one, and the links of edges are circles. So `P` is a closed 3-pseudomanifold.

*Orientation.* `P` without its vertices is an orientable 3-manifold. Orient the 3-cells at `(v, 0)` by the orientation of `L_v`. The 3-cells with more than one vertex in `K x {0}` are `e x ij`, for an edge `ij` of `Y_e*`, and `f x a_f` and `f x b_f`. If `i -> j` is the direction of `C_e`, then at the end `v` of `e` the orientation of `e x ij` is `[e:v]` times (the direction of `e` away from `v`, `i`, `j`). Both the sign and the direction change at the other end, so the two ends agree. By the rule for `m * Z_f`, the orientation of `f x a_f` at each of its three vertices is that of `f` followed by the direction of `a_f`, and for `f x b_f` it is the opposite one. At `(v, h)` take the orientation of `L_v` times `(-1)^n`, where `n` is the number of `i` with `h_i = 2`. This agrees along the edges in the directions of the cube, since `h_i -> 2 - h_i` reverses the orientation.

## Conclusion

*Theorem 1.* Step 5 gives the cells `s x (face of the cube)` of `P` hyperbolic metrics that depend on a small number `z > 0`, agree on common faces, and after multiplication by `1/z` converge to the product metric. The vertex links are then the complexes `L_v` with metrics close to those of Step 3. By Lemma C' and Lemma D they are CAT(1) for small `z`, and `P` has curvature `<= -1` by the link condition. Nothing in Step 5 depends on the dimension. `K x {0}` is a retract. The universal cover of `P` is CAT(-1), so it is contractible and Gromov hyperbolic. Hence `P` is aspherical, `pi_1(P)` is torsion-free and word-hyperbolic, and the retraction makes `pi_1(K)` a retract of `pi_1(P)`. QED

*Theorem 2.* Sandhu and Thom (arXiv:2610.24836, Theorem A and Proposition 4.2) have a finite connected complex of hyperbolic triangles of curvature `<= -1` whose group is not sofic. Take it as `K`. Subgroups of sofic groups are sofic, so `pi_1(P)` is not sofic. Residually finite groups are sofic. QED

*Handlebodies in the place of cones.* Remove from `P` small open cones around the vertices whose links are not 2-spheres. What is left is a compact 3-manifold `M_0`, whose boundary consists of closed orientable surfaces, and `P` is `M_0` with a cone over each boundary surface. If handlebodies are glued to the boundary surfaces instead, by any homeomorphisms, we get a closed 3-manifold. Its group is residually finite, by J. Hempel's theorem and geometrization. (`M_0` is orientable, and each handlebody has a connected boundary, so it can be oriented to fit any gluing.)

*The curve in the consequences.* Let `g` be a nontrivial element of `pi_1(P)` that lies in every subgroup of finite index; it exists, as the intersection of these subgroups is normal and not trivial. All conjugates of `g` lie in all of them too, so a closed curve in the class of `g` lifts to closed curves only, in every finite covering.
