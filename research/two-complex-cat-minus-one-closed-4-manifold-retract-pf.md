---
rg: 2
id: two-complex-cat-minus-one-closed-4-manifold-retract-pf
kind: route
title: Put the 2-complex into a cube-like 4-manifold whose vertex links are 3-spheres triangulated without empty squares off the link graphs, then shrink to hyperbolic cells
target: two-complex-cat-minus-one-closed-4-manifold-retract
requires: []
---

Conventions. Simplicial complexes are finite. A subcomplex `Z` of `Y` is *full* if every simplex of `Y` with all vertices in
`Z` lies in `Z`. *Piecewise spherical* (PS), *closed geodesic* (a closed local geodesic) and *CAT(1)* are as in Bridson and
Haefliger, *Metric Spaces of Non-Positive Curvature* [BH]. The *orthogonal join* of spherical simplices `a, b` is the spherical
simplex `a * b` in which every point of `a` has distance `pi/2` from every point of `b`. A simplex is *all-right* if its edges
have length `pi/2`. `sys(L)` is the infimum of the lengths of closed geodesics of `L`. A PS complex `L` is *extra large* if
`sys(Lk(s,L)) > 2 pi` for every simplex `s` of `L`, including the empty one.

If `K` is a point, take a closed hyperbolic 4-manifold. From now on `K` has an edge.

## Step 0. A Euclidean metric with links larger than 2 pi

Subdivide `K` by geodesics into a simplicial complex with nondegenerate hyperbolic triangles (two barycentric subdivisions).
Curvature `<= -1` says that in the link graph of every vertex each embedded cycle has length at least `2 pi`. Replace each
triangle by the Euclidean triangle with the same side lengths. The angles of a nondegenerate hyperbolic triangle are strictly
smaller than those of the Euclidean one, so every angle grows. We get a simplicial complex, again called `K`, with Euclidean simplices, and:

(0) for every vertex `v`, the link `G_v` is a simplicial graph with edge lengths in `(0, pi)`, and every embedded cycle of
`G_v` is longer than `2 pi`.

Vertices of `G_v` are the vertices `w` adjacent to `v`; edges `ww'` of `G_v` are the triangles `vww'` of `K`.

## Step 1. A lemma on links

Let `L` be a simplicial complex whose vertex set is a disjoint union `V' + U`. For `u` in `U` let `r(u)` be the set of vertices
in `V'` adjacent to `u`. Suppose:

- (L1) the full subcomplex `G` on `V'` is a graph (dimension at most 1), and `L` has a PS metric in which each simplex is the
  orthogonal join of a simplex of `G` and an all-right simplex with vertices in `U`; the edges of `G` have length in `(0, pi)`;
- (L2) every embedded cycle of `G` is longer than `2 pi`;
- (L3) for each `u` in `U`, the set `r(u)` is empty or the vertex set of a simplex of `G`;
- (L4) if `u, u'` in `U` are adjacent, then `r(u)` is contained in `r(u')` or `r(u')` in `r(u)`;
- (L5) if `t` is a set of pairwise adjacent vertices in `U`, and `s` is empty or the vertex set of a simplex of `G` with `s`
  contained in `r(u)` for all `u` in `t`, then the union of `s` and `t` spans a simplex of `L`;
- (L6) if `u, u'` in `U` are distinct and not adjacent, then any two vertices of `L` that are adjacent to both are adjacent to
  each other.

**Lemma A.** Then `L` is extra large.

*Links stay in the class.* Let `u` be in `U`. By (L5), `Lk(u)` is the full subcomplex on the neighbours of `u`: a simplex of `L`
whose vertices are adjacent to `u` is `s * t` with `s` in `r(u)`, and `s` with `t + {u}` satisfies (L5). Its part in `V'` is
the simplex `r(u)`. The induced metric is of the form (L1). (L2) is empty. In (L3) and (L4) the sets `r(u')` are replaced by
their intersections with `r(u)`, and both conditions survive. (L5) and (L6) restrict. Let `w` be in `V'`. In `s * t` with
`w` in `s`, the link of `w` is `(s - w) * t`, where `s - w` is empty or one vertex; so `Lk(w)` is all-right. Its part in `V'`
is the set of neighbours of `w` in `G`, without edges, because `G` has dimension at most 1. (L2) is empty. (L3) holds, since
`r(u) - w` has at most one element. (L4): if `u, u'` are adjacent and `r(u) = {w,w'}`, `r(u') = {w,w''}`, then `w' = w''` by
(L4). (L5) restricts. Two neighbours of `w` in `G` may be adjacent in `L` but not in `Lk(w)`; by (L3) no vertex in `U` is adjacent to
`w` and to both of them, and all other pairs are covered by (L5), so (L6) restricts too. So the links of all vertices, and by induction of all simplices, are again in the class.

So it is enough to show `sys(L) > 2 pi`, by induction on the dimension. In dimension 0 there are no closed geodesics. For
dimension at least 1 all vertex links are extra large by induction, hence CAT(1) [BH, II.5.4; Davis, *The Geometry and Topology of
Coxeter Groups*, Theorem I.3.5]. So `L` is locally CAT(1). In a compact locally CAT(1) space a limit of closed geodesics of bounded length is a closed geodesic whose length is
the limit, so it is enough to exclude a closed geodesic `c` of length at most `2 pi`.

*Arcs in stars.* For `u` in `U` let `B(u)` be the open star of `u`. All neighbours of `u` have distance `pi/2` from `u` and all
simplices at `u` are orthogonal joins with `u`. So the closed star is the spherical cone of radius `pi/2` over `Lk(u)`, and
`B(u)` is its open part. Suppose that `c` meets `B(u)`. Let `J` be a component of `c` in `B(u)`. If `J` misses `u`, then
`J` is not radial, since a radial arc runs into `u`. So its radial projection to `Lk(u)` is a non-constant local geodesic, and in the polar coordinates given by the distance from `u` and the length of
the projection, `J` is an arc of a great circle in an open hemisphere of the 2-sphere. A great circle leaves an open hemisphere after length `pi`,
so `c` is not contained in `B(u)`, `J` runs from boundary to boundary, `J` has length `pi`, and the projection has length `pi`. As `Lk(u)` is CAT(1), a local geodesic of length `pi` is a geodesic
[BH, II.1.4]. If `J` passes through `u`, it consists of two radial segments of length `pi/2` whose directions have distance at
least `pi`. In both cases `J` has length `pi`, and its end points `p, q` in `Lk(u)` satisfy

(*) `d(p, q) >= pi`, measured in `Lk(u)`.

A single simplex of `L` has diameter less than `pi`, because edges of `G` are shorter than `pi`. So by (*):

(**) `p` and `q` do not lie in one simplex of `Lk(u)`.

*The set A.* Let `A` be the set of `u` in `U` such that `c` meets `B(u)`.

- *`A` is empty.* Then `c` lies in `G`, so it is a closed geodesic of a graph. It contains an embedded cycle, so it is longer
  than `2 pi` by (L2). Contradiction.
- *`A` contains distinct `u, u'` that are not adjacent.* Then `B(u)` and `B(u')` are disjoint, and `c` contains an arc of length
  `pi` in each. So `c` has length exactly `2 pi`, and both arcs have the same end points `p, q`. The point `p` lies in `Lk(u)` and
  in `Lk(u')`, so the vertices of the simplex carrying `p` are adjacent to both `u` and `u'`; the same holds for `q`. By (L6)
  all these vertices are pairwise adjacent. Those in `V'` lie in `r(u)`, so by (L5) they all span a simplex of `Lk(u)`. This
  contradicts (**).
- *`A` is not empty and its elements are pairwise adjacent.* By (L4) the sets `r(a)`, `a` in `A`, form a chain. Choose `u` in `A`
  with `r(u)` smallest. Take an arc `J` of `c` in `B(u)` with end points `p, q`. If a vertex in `U` belongs to the simplex
  carrying a point of `c`, then `c` meets its open star, so the vertex is in `A`. So the simplices carrying `p` and `q` have their
  vertices in `(A - u) + r(u)`. As `r(u)` is contained in `r(a)` for all `a` in `A`, (L5) says that `A + r(u)` spans a simplex.
  So `p` and `q` lie in one simplex of `Lk(u)`. This contradicts (**).

This proves Lemma A.

## Step 2. The special subdivision of Przytycki and Swiatkowski

For a simplicial complex `Y` of dimension at most 3 let `Y*` be its special subdivision (P. Przytycki and J. Swiatkowski,
*Flag-no-square triangulations and Gromov boundaries in dimension 3*, Groups Geom. Dyn. 3 (2009), 453--468, Definitions 2.2
and 2.8). On edges it is the barycentric subdivision. On 2-simplices it is a subdivision into 10 triangles, determined by the
2-simplex. We use:

- (S1) `Y*` is a flag complex, and in every 4-cycle of its 1-skeleton two opposite vertices are adjacent (Proposition 2.13);
- (S2) if `Z` is a subcomplex of `Y`, then `Z*` is a full subcomplex of `Y*` (Lemma 2.10);
- (S3) if `xy` is an edge of `Y*` and `s` is the smallest simplex of `Y` whose subdivision contains `xy`, then `x` or `y` is an
  interior point of `s` (Lemma 2.9, together with Lemma 2.10).

**Lemma B.** Let `Z` be a full subcomplex of `Y`, and let `b` be a vertex of `Y*` not in `Z*`. Then any two distinct vertices of
`Z*` adjacent to `b` are adjacent to each other.

*Proof.* Let `x` in `Z*` be adjacent to `b`, and let `s` be as in (S3) for the edge `bx`. If `x` were interior to `s`, then `s` would
be a simplex of `Z`, and `b` would be in `Z*`. So `b` is interior to `s`; that is, `s` is the simplex carrying `b`. Hence all
vertices of `Z*` adjacent to `b` lie in `s` and in `Z`. As `Z` is full, `s` meets `Z` in one face `f`, and `f` is not `s`. If `s` has
dimension 1, then `f` is a vertex and there is nothing to prove. If `s` has dimension 2, then `f` is a vertex or an edge. In the
subdivided 2-simplex with vertices `q1, q2, q3` and side midpoints `p1, p2, p3` (`pi` opposite to `qi`) the interior vertices
`c1, c2, c3` are pairwise adjacent, and the other neighbours of `ci` are `qi` and the two midpoints `pj`, `j` not `i`. On the side
`q2 q3` the vertex `c1` has no neighbour, `c2` has the neighbours `q2, p1`, and `c3` has the neighbours `q3, p1`. These pairs are
adjacent. If `s` has dimension 3, then `f` lies in a 2-dimensional face of `s`, and this is Lemma 2.11 of the paper.

## Step 3. The link spheres

*Circles.* For each triangle `f` of `K` let `Z_f` be a circle triangulated with three vertices.

*Planar surfaces.* For each edge `e` of `K`, let `Y_e` be a 2-sphere with one open disc removed for each triangle `f` containing `e`.
Triangulate it so that the boundary circles are pairwise disjoint, each has three vertices, and each is a full subcomplex.
Identify the boundary circle belonging to `f` with `Z_f`. Orientations: orient the simplices of `K`, the circles `Z_f` and the
surfaces `Y_e`, and choose the identifications so that the boundary circle of `Y_e`, with its boundary orientation, goes to `Z_f`
with degree `[f:e]` (the incidence number, 1 or -1).

*Surfaces.* For each vertex `v` of `K` let `F_v` be the union of the `Y_e` over the edges `e` containing `v`, glued along the `Z_f`
over the triangles `f` containing `v`. Each such `f` has exactly two edges at `v`. So `F_v` is a closed surface, and:

(F) for distinct edges `e, e'` at `v`, the intersection of `Y_e` and `Y_e'` is `Z_f` if `e` and `e'` are sides of a triangle `f`,
and it is empty otherwise. Three different `Y_e` in `F_v` have no common point.

Since the `Z_f` are full in the `Y_e`, `F_v` is a simplicial complex and each `Y_e` is full in it. Give `Y_e` the sign `[e:v]`. The
two orientations induced on `Z_f` cancel, because the boundary of the boundary of `f` is 0. So `F_v` is oriented.

*Handlebodies.* For a vertex `w` of `G_v` write `Y_w = Y_e` for `e = vw`, and for an edge `ww'` of `G_v` write `Z_ww' = Z_f` for
`f = vww'`. Let `N_v` be the simplicial complex consisting of `G_v`, of `F_v` subdivided to `F_v*`, and of the joins

`w * t` for `t` in `Y_w*`,  and  `ww' * t` for `t` in `Z_ww'*`.

Let `m` be the midpoint of an edge `ww'` of `G_v`. The discs `m * Z_ww'*`, over all neighbours `w'` of `w`, fill the holes of `Y_w*`, so
together they form a 2-sphere. Let `B_w` be the cone from `w` over this 2-sphere, that is, the union of `w * Y_w*` and of the halves
`[w,m] * Z_ww'*`. It is a 3-ball. The balls `B_w` cover `N_v`. If `w, w'` are adjacent, then `B_w` and `B_w'` meet in the disc
`m * Z_ww'*`; otherwise they are disjoint, by (F). So `N_v` is a union of 3-balls, one for each vertex of `G_v`, glued along
disjoint discs in their boundaries, one for each edge. Its
boundary is `F_v*`. It is orientable, because the orientation of `F_v` extends over the balls. So `N_v` is a disjoint union of
orientable handlebodies, and it embeds piecewise linearly in the 3-sphere.

*Complements.* Let `X_v` be the closure of the complement of `N_v` in the 3-sphere. It is a compact PL 3-manifold with boundary
`F_v`. The triangulation `F_v` of the boundary extends to a triangulation of `X_v` (M. A. Armstrong, *Extending triangulations*,
Proc. Amer. Math. Soc. 18 (1967), 701--704). Starring the simplices of `X_v` that are not in `F_v` but have all vertices in `F_v`,
in order of decreasing dimension, we may assume that `F_v` is full in `X_v`. So each `Y_e`, for `e` containing `v`, is full in `X_v`.

*Links.* Put `L_v = N_v + X_v*`, glued along `F_v*`. It is a triangulated 3-sphere: simplices of `X_v*` with all vertices in `F_v*`
lie in `F_v*` by (S2). Give each simplex `s * t`, with `s` in `G_v` and `t` in `X_v*`, the metric of the orthogonal join of `s` (with
the length from Step 0) and an all-right simplex.

**Lemma C.** `L_v` is extra large.

*Proof.* We check the hypotheses of Lemma A with `V'` the vertex set of `G_v` and `U` the vertex set of `X_v*`. For `u` in `U`, `r(u)` is
the set of `w` with `u` in `Y_w*`.

- (L1) holds by construction, and (L2) is (0).
- (L3) follows from (F): if `u` lies in `Y_w*` and `Y_w'*`, then `w, w'` are adjacent, and there is no third one.
- (L4). Suppose that `u, u'` are adjacent, `w` is in `r(u)` but not in `r(u')`, and `w'` is in `r(u')` but not in `r(u)`. The edge
  `uu'` lies in `X_v*`. By (S3) one of its end points, say `u`, is interior to the smallest simplex `s` of `X_v` whose subdivision
  contains the edge. As `u` lies in `Y_w`, the simplex `s` belongs to `Y_w`. So `u'` lies in `Y_w*`, a contradiction. The other
  case is the same with `w'`.
- (L5). `t` is a simplex of `X_v*` by (S1). If `s = {w}`, then the vertices of `t` lie in `Y_w*`, which is full by (S2), so `t` is in
  `Y_w*` and `w * t` is a simplex. If `s = {w, w'}`, the same argument with `Z_ww'*` applies.
- (L6). Let `u, u'` in `U` be distinct and not adjacent, and let `a, b` be distinct and adjacent to both. If `a, b` are in `U`, use
  (S1) for the 4-cycle `u a u' b`. If `a, b` are in `V'`, they lie in `r(u)`; use (L3). Let `a = w` be in `V'` and `b` in `U`, and
  suppose that `b` is not adjacent to `w`. Then `u, u'` lie in `Y_w*` and `b` does not. By Lemma B with `Y = X_v` and `Z = Y_w`,
  the vertices `u, u'` are adjacent. Contradiction.

*Compatibility.* For an edge `e = vv'` of `K` the complex `Y_e*` is a subcomplex of `X_v*` and of `X_v'*`. For a triangle `f` with
vertices `v, v', v''` the circle `Z_f*` is a subcomplex of all three.

## Step 4. The closed 4-manifold

Let `M` be the simplicial complex obtained from the disjoint union of the `X_v*`, over all vertices `v` of `K`, by identifying the
two copies of `Y_e*` for every edge `e`. By (F) and (S2) this is a simplicial complex, `X_v*` and `X_v'*` meet in `Y_e*` if `e = vv'` is
an edge and are disjoint otherwise. For a simplex `t` of `M` let `s(t)` be the set of vertices `v` with `t` in `X_v*`. By (F), it is a
vertex, an edge, or the vertex set of a triangle of `K`. Regard `s(t)` as a closed simplex of `K`.

Let `I` be the vertex set of `M`, and let `P` be the set of all `(x, h)` in `K x [0,2]^I` such that `t = {i : 0 < h_i < 2}` is empty, or
spans a simplex of `M` with `x` in `s(t)`.

- `P` is a subcomplex of the cell complex `K x [0,2]^I`. Its cells are `s x (a face of the cube with free coordinates t)`, for `s` a
  face of `s(t)` or, if `t` is empty, any simplex of `K`. If `t'` is a face of `t`, then `s(t')` contains `s(t)`, so `P` is closed.
- `P` contains `K x {0}`, and `(x, h) -> (x, 0)` is a retraction of `P` onto it.
- `P` is connected: a coordinate `h_i` can be changed from 0 to 2 along an edge over any vertex `v` with `i` in `X_v*`, and `K x {h}` is
  connected.
- The vertices of `P` are the pairs `(v, h)` with `h` in `{0,2}^I`. The simplices of the link of `(v, h)` correspond to the pairs
  `(s, t)`, not both trivial, with `v` in `s`, and `s` in `s(t)` if `t` is not empty. Writing `s = v * s'`, this is the join `s' * t`
  with: `t` in `X_v*` if `s'` is empty, `t` in `Y_w*` if `s' = w`, `t` in `Z_ww'*` if `s' = ww'`, and `s'` in `G_v` arbitrary if `t`
  is empty. So the link is `L_v`. With the product metric (`K` Euclidean as in Step 0, the interval `[0,2]` standard) it is `L_v` with
  the metric of Step 3.

Each `L_v` is a triangulated 3-sphere, and every triangulated 3-manifold is combinatorial. So `P` is a closed PL 4-manifold.

## Step 5. Hyperbolic cells

Let `z > 0` be small. For a simplex `s` of `K` with vertices `a` and edge lengths `l_ab`, and for `k >= 0`, we define a polytope
`C_z(s, k)` in hyperbolic space of dimension `dim s + k`. In Minkowski space with form `< , >` choose orthonormal spacelike vectors
`n_1, ..., n_k` and vectors `f_a` orthogonal to them with

`<f_a, f_b> = - cosh(z l_ab) - k sinh(z)^2`.

This is possible for small `z`, uniquely up to isometry: `-<f_a,f_a> = 1 + k sinh(z)^2`, and the differences `f_a - f_0` have a Gram
matrix equal to `z^2` times that of the Euclidean simplex `s`, up to `O(z^4)`. So the Gram matrix of the `f_a` has signature
`(dim s, 1)`. For `g` in `{1,-1}^k` put `v_(a,g) = f_a + sinh(z) (g_1 n_1 + ... + g_k n_k)`. Then

`<v_(a,g), v_(b,g')> = - cosh(z l_ab) - 2 sinh(z)^2 m`, where `m` is the number of `j` with `g_j` not equal to `g'_j`.

So the `v_(a,g)` are points of hyperbolic space. Let `C_z(s,k)` be their convex hull. The cone over it is the set of all
`sum x_a f_a + sum y_j n_j` with `x_a >= 0` and `|y_j| <= sinh(z) sum x_a`. As the `f_a` and `n_j` are linearly independent, `C_z(s,k)` has the
combinatorial type of `s x [0,2]^k`. The inner products of the vertices do not depend on `k`, only on `l_ab` and `m`. So the face
belonging to a face `s'` of `s` and a face of the cube with `k'` free coordinates is isometric to `C_z(s',k')`, by the map
that respects the labels. Hence we may give each cell `s x (face of the cube)` of `P` the metric of `C_z(s,k)`, and these metrics
agree on common faces. Call the result `P_z`.

If the metric of `C_z(s,k)` is multiplied by `1/z`, then for `z -> 0` it converges to the product of the Euclidean simplex `s` and
`[0,2]^k`. So the link of a vertex `(v,h)` in `P_z` is `L_v` with a PS metric that converges, simplex by simplex, to that of Step 3. In particular its edge lengths converge. All these edges are shorter than in Step 3: the cosines of the angles that tend to `pi/2` are `tanh(z l/2) tanh(z)` and `tanh(z)^2`, and hyperbolic triangles have smaller angles than Euclidean ones with the same sides. So the strict inequality in Lemma C is needed.
By Lemma C and the following lemma, the vertex links of `P_z` are CAT(1) for small `z`, and `P_z` has curvature `<= -1` by the link condition [BH, II.5.2; Davis, Theorem I.3.5].

**Lemma D.** Let `L` be a finite PS simplicial complex such that neither `L` nor any link `Lk(s, L)` contains a closed geodesic of length at most `2 pi`. (Every extra large complex is of this kind.) Then there is `delta > 0` such that every PS metric on the same complex whose edge lengths differ from those of `L` by less than `delta` is CAT(1).

*Proof.* Conventions: complexes need not be connected, and points in different components have distance infinity. The empty complex is CAT(1), its join with a space `A` is `A`, and the cone over it is a point. The round sphere of dimension -1 is empty. The distance to the empty set is infinity. We use three facts.

- (BH1) A finite PS complex is CAT(1) if and only if the links of its vertices are CAT(1) and it contains no isometrically embedded circle of length less than `2 pi` [BH, II.5.4]. (An isometrically embedded circle of length `l` is a map from a circle of length `l` that preserves distances, where the distance on the circle is the length of the shorter arc. It is a closed geodesic.)
- (BH2) The spherical cone over a CAT(1) space is CAT(1), and so is the spherical join of a round sphere and a CAT(1) space [BH, II.3.14 and II.3.15]. A CAT(1) space has only one geodesic between two points at distance less than `pi`. So it contains no isometrically embedded circle of length less than `2 pi`: two opposite points of the circle would be joined by two geodesics.
- (BH3) A spherical simplex is determined by its edge lengths. Its points are `|sum t_i v_i|^(-1) sum t_i v_i`, where the `v_i` are the vertices, as linearly independent unit vectors, `t_i >= 0` and `sum t_i = 1`. We call the `t_i` the coordinates of the point. They are compatible with passing to a face.

We use induction on the dimension of `L`. In dimension at most 0 (this includes the empty complex, which is the link of a maximal simplex) there is nothing to show. Suppose that the lemma is false for `L`. Then there are PS metrics `L_n` on the same complex that are not CAT(1), and whose edge lengths converge to those of `L`.

*The links.* Let `s` be a nonempty simplex. `Lk(s, L)` has smaller dimension and satisfies the hypothesis of the lemma, since a link in a link is a link. The edge lengths of `Lk(s, L_n)` are dihedral angles of simplices of `L_n`, so they converge to those of `Lk(s, L)`. By induction, and since there are only finitely many `s`, all `Lk(s, L_n)` with `s` nonempty are CAT(1) for large `n`. We consider only such `n`. By (BH1), `L_n` contains an isometrically embedded circle `c_n` of length `l_n < 2 pi`. After passing to a subsequence, `l_n` converges to a number `l` in `[0, 2 pi]`.

*Comparison.* Let `h_n : L_n -> L` be the map that preserves the coordinates in (BH3). On each closed simplex the metric tensors of `L_n`, written in the coordinates `t_i`, converge uniformly to that of `L`, which is positive definite. So there are numbers `q_n >= 1` that converge to 1 such that `h_n` multiplies the length of each path by a factor between `1/q_n` and `q_n`. Distances are infima of lengths of paths. So `h_n` also changes distances by a factor between `1/q_n` and `q_n`.

*First case: `l > 0`.* Parametrize `c_n` by the circle `R/Z`, proportionally to arc length. The maps `h_n c_n` are Lipschitz with a common constant, and `L` is compact. By the theorem of Arzela and Ascoli we may assume that they converge uniformly to a map `c : R/Z -> L`. For `a, b` in `R/Z`, at distance `|a - b|` in `R/Z`, the distance of `h_n c_n(a)` and `h_n c_n(b)` lies between `l_n |a - b| / q_n` and `q_n l_n |a - b|`. So the distance of `c(a)` and `c(b)` is `l |a - b|`. Hence `c` is an isometrically embedded circle in `L` of length `l <= 2 pi`, so a closed geodesic. This contradicts the hypothesis on `L`.

*Second case: `l = 0`.* We may assume that the points `h_n c_n(0)` converge to a point `x` of `L`. Let `s` be the simplex that contains `x` in its interior, and let `y_n` be the point of `L_n` with `h_n(y_n) = x`. It lies in the interior of `s` too. For a simplex `t` that contains `s` let `e_n(t)` be the distance, measured in the spherical simplex `t` of `L_n`, from `y_n` to the union of the faces of `t` that do not contain `s`. Let `e_n` be the minimum of `pi/2` and of all `e_n(t)`. Let `e` be the number defined in the same way for `x` in `L`. Then `e > 0`, since `x` does not lie on a face that does not contain `s`, and `e_n` converges to `e`, since all these distances depend continuously on the edge lengths. So `e_n > e/2` for large `n`.

In each `t`, every geodesic that starts at `y_n` and points into `t` has at least the length `e_n` before it leaves `t`. So the points of `L_n` that can be reached from `y_n` by such a geodesic of length less than `e_n` form a ball `U_n` of radius `e_n` in the spherical cone over `Lk(y_n, L_n)`, with cone point `y_n`, and `U_n` is the open ball of radius `e_n` around `y_n` in `L_n`. If `p` and `q` have distance less than `e_n/2` from `y_n`, then a path from `p` to `q` that is shorter than the way over `y_n` stays in `U_n`, both in `L_n` and in the cone. So `p` and `q` have the same distance in `L_n` and in the cone. (This is [BH, I.7.16].)

The distance of `c_n(0)` and `y_n` is at most `q_n` times the distance of `h_n c_n(0)` and `x`, so it converges to 0, and so does the length of `c_n`. So for large `n` all of `c_n` has distance less than `e/4 < e_n/2` from `y_n`. Hence `c_n` is an isometrically embedded circle of length `l_n < 2 pi` in the spherical cone over `Lk(y_n, L_n)`. But `Lk(y_n, L_n)` is the join of a round sphere of dimension `dim s - 1` and `Lk(s, L_n)`, which is CAT(1). By (BH2) the cone is CAT(1) and contains no such circle. This is a contradiction. []

*Remarks.* (1) The proof needs no radius that is uniform for all points and all metrics near `L`; the limit point `x` tells which cone to use. The second case also shows, from the condition on the links alone, that for some `r > 0` no PS metric close enough to `L` has an isometrically embedded circle of length less than `r`. (By the lemma itself, `r = 2 pi` works.) (2) The lemma is a case of a lemma of Moussong (*Hyperbolic Coxeter groups*, thesis, 1988, Lemma 5.11), which we know only as quoted in a draft of 2007 of Davis' book, Lemma I.6.7. As quoted there, for arbitrary PS complexes and without a condition on the links, it is too general: the first review of this route has an example.

## Step 6. Conclusion

`P` with the metric of `P_z` is a closed PL 4-manifold of curvature `<= -1`, and `K x {0}` is a retract. By the Cartan--Hadamard theorem
the universal cover is CAT(-1), so it is contractible and Gromov hyperbolic. Hence `P` is aspherical, `pi_1(P)` is word-hyperbolic
and torsion-free, and the retraction makes `pi_1(K)` a retract of `pi_1(P)`.

**Remark (not used).** With `>= 2 pi` in place of `> 2 pi` in (L2), the proof of Lemma A excludes closed geodesics shorter than `2 pi`. So a finite
piecewise Euclidean 2-complex of curvature `<= 0` is a retract of a closed 4-manifold with a piecewise Euclidean metric of curvature
`<= 0`. This is known: it follows from Davis' Theorem 12.8.1, cited in the claim, applied to a closed
triangulated 4-manifold that contains the complex as a full subcomplex.
