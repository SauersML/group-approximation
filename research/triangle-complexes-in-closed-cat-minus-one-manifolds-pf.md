---
rg: 2
id: triangle-complexes-in-closed-cat-minus-one-manifolds-pf
kind: route
title: One arithmetic hyperbolic manifold with corners, glued along a colored pattern that keeps the complex and turns everything around it into slit surfaces
target: triangle-complexes-in-closed-cat-minus-one-manifolds
requires: []
---

`K` and `n >= 4` are as in the claim. `D` is the hyperbolic triangle with three angles `pi/4`; its vertices `w_0, w_1, w_2` have the colors `0, 1, 2`, and `s_i` is the side opposite to `w_i`. There are `n + 1` *types*: `e_0, e_1, e_2, f_3, f_4, ..., f_n`.
A graph has no double edges unless we say so. "All-right" means that all edges of a spherical simplex or complex have length `pi/2`. "Sphere" for a complex means PL sphere.

## Step 1. The piece X

**Lemma 1.** There is a compact hyperbolic `n`-manifold with corners `X` such that every codimension-one face has a type and

(a) two different faces of the same type are disjoint, and at every point the walls through it are in general position;
(b) where faces of the types `e_i` and `e_j` with `i != j` meet, the dihedral angle is `pi/4` or `3 pi/4`; all other pairs of faces of different types meet at the angle `pi/2`, if they meet;
(c) no point lies on faces of all three types `e_0, e_1, e_2`;
(d) `X` contains an embedded totally geodesic copy of `D`. The points inside `D` lie on faces of the types `f_3, ..., f_n` and no others; the points inside the side `s_i` lie, in addition, on a face of type `e_i`; the vertex `w_k` lies, in addition, on faces of the types `e_i` and `e_j`, `{i, j, k} = {0, 1, 2}`, and their angle there is `pi/4`.

*Proof.* Let `O = Z[sqrt2]`, `sigma` its nontrivial automorphism, and `L` the free `O`-module with basis `e_0, e_1, e_2, f_3, ..., f_n` and the symmetric form with `<v, v> = 2` for each basis vector, `<e_i, e_j> = -sqrt2` for `i != j`, and all other products `0`.
On the span of the `e_i` the eigenvalues are `2 - 2 sqrt2 < 0` and twice `2 + sqrt2 > 0`; after `sigma` they are `2 + 2 sqrt2` and twice `2 - sqrt2`, all positive. So the form has signature `(n, 1)` and its conjugate is positive definite. Let `H` be the hyperbolic space of negative lines in `L tensor R`. A vector `v` with `<v, v> = 2`
defines the hyperplane `v^perp` in `H`. The hyperplanes of `f_3, ..., f_n` meet in a hyperbolic plane, and the lines of `e_0, e_1, e_2` in it bound a triangle with the angles `pi/4`, because `<e_i, e_j> = -2 cos(pi/4)`. This is `D`, and `e_i^perp` contains `s_i`.

For an integer `r >= 5` let `Lambda` be the group of isometries of `L` that are the identity modulo `r`. It is discrete and cocompact on `H` (the form is anisotropic because its conjugate is definite; Borel and Harish-Chandra), it is torsion-free, as `r >= 3`, and does not contain `-1`. So it acts freely on `H`. For each type `a` let `F_a` be the set of all `v` in `L` with
`<v, v> = 2` that are congruent modulo `r` to the basis vector `a`. `Lambda` preserves each `F_a`. The hyperplanes `v^perp`, for `v` in some `F_a`, are called walls, of type `a`.

*Local finiteness.* Let `B` be a compact subset of `H`. If `v^perp` contains a point `x` of `B`, then `v` has length bounded in terms of `B` for the positive definite form that changes the sign on the line `x`, and `sigma(v)` has norm 2 for the conjugate form. As `L` is a lattice in the product of the two real spaces, only finitely many `v` in `L` with `<v, v> = 2`
have a hyperplane that meets `B`.

*Two walls that meet.* Let `v` be in `F_a` and `w` in `F_b`, and let `v^perp` and `w^perp` meet in `H`. Then `v` and `w` lie in a positive definite space, so `x = <v, w>` has `|x| <= 2`; also `|sigma(x)| <= 2`. The number `t = <a, b>` is `2`, `-sqrt2` or `0`, so it satisfies the same bounds, and `x - t` lies in `r O`. If `x - t` were not `0`, its norm would be at least `r^2 >= 25` in
absolute value, but it is at most `4 * 4`. So `x = t`. For `a = b` this gives `<v - w, v - w> = 0`, hence `v = w`. So different walls of the same type are disjoint. Walls of the types `e_i` and `e_j` that meet do so at an angle with cosine `+-sqrt2/2`, and all other pairs are orthogonal. Three walls of the types `e_0, e_1, e_2` have no common point, since the matrix of their
products has the negative eigenvalue `2 - 2 sqrt2`. The normal vectors of the walls through a point have different types and span a positive definite space with the Gram matrix of a subset of the basis that does not contain all three `e_i`; this matrix is nonsingular, so the walls are in general position.

*The choice of `r`.* By local finiteness only finitely many `v` in `L` with `<v, v> = 2` have a hyperplane that meets `D`. The basis vectors are among them. Take `r` so large that no two of these vectors are congruent modulo `r`. Then the only walls that meet `D` are the hyperplanes of the basis vectors. Take `r` also so large that no element of `Lambda` other than `1` moves `D` to a set that meets `D`.

*Definition of `X`.* Let `C` be the closure of the component of the complement of all walls in `H` that contains the points near an inner point of `D` with `<x, f_j> > 0` for all `j`, for a fixed sign of the vectors `x`. `C` is convex. Its stabilizer in `Lambda` acts cocompactly on it, by local finiteness and because `Lambda` is cocompact. `X` is the quotient. (a), (b) and (c) hold for `C` by what was shown. They pass to `X`: if `g` is in the stabilizer of `C` and a face `F` of `C` meets `gF`, then `F` and `gF` lie on walls of the same type that meet, so these walls are equal and `gF = F`. So the faces of `X` are embedded, and different faces of the same type stay disjoint.
For (d): the intersection of `C` with the plane of `D` lies on one side of each line `e_i^perp`, so in `D`; and it contains `D`, as no other wall meets `D`. `D` embeds in `X` by the choice of `r`. QED

*Corners.* Let `x` be a point of `X` and `T` the set of types of the faces through `x`. The space of directions at `x` is the spherical join of `S^(n - |T| - 1)` and a simplex with `|T|` vertices. We name the vertex opposite to the face of type `a` by `a`. If `T` contains at most one of the `e_i`, the simplex is all-right. If `T` contains `e_i` and `e_j`, it is the join
of the edge from `e_i` to `e_j`, of length `theta = pi/4` or `3 pi/4`, with an all-right simplex. At the vertex `w_k` of `D` the direction towards `w_i` is the vertex `e_i`.

## Step 2. A thickening of K

**Lemma 2.** There is a finite simplicial complex `J` that contains `K` as a full subcomplex, such that the link of every vertex of `K` in `J` is a combinatorial `(n-1)`-sphere and every simplex of `J` lies in a simplex with a vertex in `K`.

*Two facts on triangulations.* (i) A PL triangulation `A` of the boundary of a compact PL manifold `M` extends to a triangulation of `M`, without subdivision of the boundary: M. A. Armstrong, *Extending triangulations*, Proc. AMS 18 (1967), 701--704, Corollary 1; another proof is in arXiv:2610.40041, Lemma A.9. In short: take a PL triangulation of `M` in which the boundary is triangulated by a subdivision `A'` of `A`, and star simplices until `A'` is full. Attach a cylinder over the boundary with `A'` on the lower end and `A` on the upper end. For the simplices `s` of `A`, by increasing dimension, the boundary of the prism `s x [0,1]` is already triangulated; cone it from an inner point. The union is a simplicial complex because `A'` is full, and a collar absorbs the cylinder.
(ii) We can also arrange that the boundary is a full subcomplex: star each simplex that has all its vertices in the boundary and is not in the boundary at an inner point. The new vertex is not in the boundary, the boundary stays as it is, and the number of bad simplices drops each time.

*Proof.* We construct the links. For a triangle `t` of `K` let `S_t` be the boundary of an `(n-2)`-simplex on `n - 1` new vertices, a sphere of dimension `n - 3 >= 1`.

For an edge `e` of `K` let `t_1, ..., t_k` be the triangles that contain it and `u_1, ..., u_k` their third vertices. Choose disjoint PL balls in `S^(n-2)`, triangulated as the cones `u_i * S_(t_i)`, and extend the triangulation of their boundaries to the closure of the complement by (i), so that the boundary is full in it, by (ii). The result is a combinatorial `(n-2)`-sphere `S_e` in which the closed star of `u_i` is `u_i * S_(t_i)`, the complex `S_(t_i)` is full, and these stars are disjoint. The vertices of `S_e` that are not in one of the stars are new.

For a vertex `w` of `K` and an edge `e = wu` write `B_e = u * S_e`, a ball of dimension `n - 1`. For two edges `e = wu` and `e' = wu'` of a triangle `t` the balls `B_e` and `B_e'` meet exactly in the subcomplex `uu' * S_t`, the star of `u'` in `S_e` joined with `u`: their common vertices are `u`, `u'` and those of `S_t`, as `Lk_K(w)` has no cycle of length 3, and `S_t` is full in `S_e` and in `S_e'`. For other pairs of edges at `w` the balls have at most one vertex in common, a vertex of `K`, as there is no cycle of length 4. Let `W_w` be the union of all `B_e`. It is a simplicial complex that contains the
graph `Lk_K(w)`. In `B_e` cut off, for each `u_i`, the half of `u u_i * S_(t_i)` that is nearer to `u_i`. What is left is still a ball, the cuts are disjoint `(n-2)`-discs in its boundary, and `W_w` is the union of these smaller balls, glued along the discs as prescribed by the graph `Lk_K(w)`. So `W_w` is a disjoint union of handlebodies with handles of index 1.

It can be made orientable: orient every `S_t`, order the vertices of each simplex of `K` by color, and choose the balls `u_i * S_(t_i)` in the oriented sphere `S_e` such that the orientation of `e * u_i * S_(t_i)` given by `S_e` is the one of `t_i * S_(t_i)`. This is possible, since an oriented ball can be put into an oriented sphere with either orientation. Then the orientations of the balls `B_e` at `w` agree on the common parts.

An orientable handlebody of dimension `n - 1 >= 3` embeds in `S^(n-1)`, also several disjoint ones. Extend the triangulation of the boundary of `W_w` to the closure of the complement by (i); its vertices outside the boundary are new. Every vertex `u` of `Lk_K(w)` is an inner point of its ball `B_e`, so no vertex of `K` is in the boundary of `W_w`. The boundary is the union of the `S_e` without the open stars of the `u_i`, so it is a full subcomplex of `W_w`. Hence `W_w` and the complement meet in exactly this subcomplex, and together they form a combinatorial sphere `S_w`, in which the star of `u` is still `B_e = u * S_e`, and `Lk_K(w)` is a full subcomplex: it is full in `W_w`, because the vertices of `K` in `B_e` are `u` and the `u_i`, and the stars of the `u_i` in `S_e` are disjoint.

`J` is the union of all cones `w * S_w`. For an edge `e = ww'` the star of `w'` in `S_w` is `w' * S_e` and the star of `w` in `S_w'` is `w * S_e`, so the cones fit together, and the link of `w` in `J` is `S_w`. `K` is full: if two vertices `w, w'` of `K` are adjacent in `J`, then `w'` is a vertex of `S_w` that lies in `K`, so it is joined to `w` in `K`. If three vertices of `K` are pairwise adjacent, say `w, u, u'`,
and span a triangle of `J`, then `u'` lies in `S_e` for `e = wu`, so it is one of the `u_i`, and `wuu'` is a triangle of `K`. Four vertices of `K` are never pairwise adjacent, because there are three colors. QED

We need one more fact on `S_w`. `G_0 = Lk_K(w)` is a full subcomplex of `S_w`, and it has no cycle with fewer than 8 edges. So a simplex of `S_w` meets `G_0` in the empty set, a vertex or an edge.

## Step 3. Slit surfaces

Let `Z` be a closed surface with a triangulation that is a simplicial complex, with vertices colored `0, 1, 2` so that adjacent vertices have different colors, and with 16 triangles at every vertex: the quotient of the tiling of the hyperbolic plane by triangles with angles `pi/8` by a sufficiently small torsion-free normal subgroup of finite index in the
reflection group of this tiling, which preserves the colors. At each vertex the colors of the 16 neighbors alternate. So every sequence of at most 4 colors, neighbors different, is the sequence of colors of an edge path in `Z` that leaves at least 4 triangles on either side at every inner vertex. Such a path is embedded if the subgroup is small enough: the angles at inner vertices are at least `pi/2`,
so in the hyperbolic plane it has no repeated vertex.

If `Z` is cut open along such a path with `m` edges, we get a compact surface with one boundary circle of `2m` edges, and at least 4 triangles meet at each boundary vertex.

Choose a color `c(i) != i` for every color `i`.

- For an edge `e` of `K` with the colors `i, j` let `Sigma_e` be `Z` cut open along a path with the colors `c(j), j, i, c(i)`. The two copies of the middle edge are the *K-sides* 1 and 2. The vertices `i`, `j` have copies `i^1, j^1` on K-side 1 and `i^2, j^2` on K-side 2. The rest of the boundary consists of two paths of two edges: the *i-side* from `i^1` over `c(i)` to `i^2`, and the *j-side* from `j^1` over `c(j)` to `j^2`.
- For a vertex `w` of `K` of color `i` let `Sigma_w` be `Z` cut open along a path with the colors `c(i), i, c(i)`. The middle vertex has the copies `i^1, i^2`. The boundary consists of two paths from `i^1` over `c(i)` to `i^2`, the *A-side* and the *B-side*.
- For a triangle `t` of `K` let `Sigma_t` be the disjoint union of two copies `D^1, D^2` of `D`.

## Step 4. The pattern and the manifold P

A *flag* is a chain `phi = (tau = sigma_d < sigma_(d+1) < ... < sigma_n)` of simplices of `J` with `dim sigma_i = i`, such that `tau` is in `K` and `sigma_(d+1)` is not in `K`. So `d` is `0`, `1` or `2`. As `K` is full, `sigma_(d+1)` has exactly one vertex outside `K`. Let `Sigma_phi = Sigma_tau`.

A *chamber* is a pair `c = (phi, delta)`, where `delta` is a triangle of `Sigma_phi`. Let `Ch` be the finite set of chambers. Every type acts on `Ch` as an involution without fixed points:

- `f_j` with `3 <= j <= n` replaces `sigma_j` in `phi` by the other `j`-simplex that fits between `sigma_(j-1)` and `sigma_(j+1)` (for `j = n`: that contains `sigma_(n-1)`), and keeps `delta`. There is exactly one other one, because the links of the vertices of `K` are spheres. It is not in `K`, and `tau` and `sigma_(d+1)` do not change, except that for `d = 2` and `j = 3` the simplex `sigma_3` changes, which is never in `K`.
- `e_i` moves from `delta` across the side of `delta` opposite to its vertex of color `i`. If this side is not in the boundary of `Sigma_phi`, we get another triangle of `Sigma_phi`, and `phi` stays. If it is in the boundary, `phi` changes as follows, and the boundary edge is identified with the edge in the same position of the new surface; colors are respected.
  - *Side of `D^m` in `Sigma_t`*: it is an edge `e` of `t`. Replace `sigma_2 = t` by the other triangle `sigma_2'` with `e < sigma_2' < sigma_3`; it is not in `K`, because `sigma_3` meets `K` in `t`. The new flag starts with `e`, and we enter `Sigma_e` through K-side `m`.
  - *K-side `m` of `Sigma_e`*: replace `sigma_2` by the other triangle `sigma_2'` with `e < sigma_2' < sigma_3`. If it is in `K`, we enter `D^m` in `Sigma_(sigma_2')`, otherwise `Sigma_e` again, through K-side `m`.
  - *i-side of `Sigma_e`*, where `w` is the end of `e` of color `i`: the new flag starts with `w < sigma_1'`, where `sigma_1'` is the other edge of `sigma_2` at `w`. It is not in `K`. We enter `Sigma_w` through the A-side.
  - *A-side of `Sigma_w`*: replace `sigma_1` by the other edge of `sigma_2` at `w`. If it is not in `K`, we enter `Sigma_w` through the A-side. If it is an edge `e` of `K`, the new flag starts with `e`, and we enter `Sigma_e` through its i-side.
  - *B-side of `Sigma_w`*: replace `sigma_2` by the other triangle between `sigma_1` and `sigma_3`, and enter `Sigma_w` through the B-side.

These rules are inverse to each other, so each `e_i` is an involution. Now let

    P = (X x Ch) / ~ ,       (x, c) ~ (x, a c)   if x lies on a face of type a.

`P` is compact. If `T` is a set of types and `c` a chamber, let `R_T(c)` be the complex that has one simplex with vertex set `T` for every chamber in the orbit of `c` under the group generated by the involutions in `T`, where the simplices of `c'` and `a c'` are glued along the faces opposite to `a`. Then the space of directions of `P` at `(x, c)` is the join of `S^(n - |T| - 1)` with
`R_T(c)`, where `T` is the set of types of the faces of `X` through `x` and the simplices have the metric described at the end of Step 1. By Lemma 1 (c), `T` contains at most two of the `e_i`.

## Step 5. The links are spheres and CAT(1)

**A lemma.** Let `S` be a finite regular cell complex, `G` its 1-skeleton, with a length for each edge. For a cell `Pi` of dimension at least 2 let `G_Pi` be the part of `G` in `Pi`, and take a new point `b(Pi)`. For a chain `Pi_1 < ... < Pi_r` of cells of dimension at least 2 take the spherical join of `G_(Pi_1)` with the all-right simplex with the vertices
`b(Pi_1), ..., b(Pi_r)`. Glue them in the obvious way, together with `G`, to a piecewise spherical complex `L(S)`. As a space it is `S`, with each cell of dimension at least 2 divided as a cone over its boundary.

**Lemma 3.** Suppose that

(1) every closed geodesic of `G` has length at least `2 pi`;
(2) if `Pi` is a cell of dimension at least 2, every geodesic path (without backtracking) in `G` of length less than `pi` whose ends lie in `G_Pi` stays in `G_Pi`.

Then `L(S)` is CAT(1). The link of a vertex of `S` in `L(S)` is an all-right flag complex, and the link of an inner point of an edge is the suspension of one.

*Proof.* Induction on the dimension of `S`; for dimension at most 1 this is (1). *Links.* The link of a vertex `x` of `S` is the all-right complex of chains of cells that contain `x` properly; the link of an inner point of an edge `g` is the suspension of the all-right complex of chains of cells that contain `g` properly. Complexes of chains are flag complexes, so these links are CAT(1) by Gromov's lemma.
The link of `b(Pi)` is the join of `L(boundary of Pi)` with the all-right complex of chains of cells above `Pi`. The boundary of `Pi` satisfies (1) and (2), so by induction this is CAT(1). The links of other points are obtained from these by taking links again and suspending. So `L(S)` is locally CAT(1). A finite piecewise spherical complex that is locally CAT(1) and has no closed geodesic of length less than `2 pi` is CAT(1) (Bridson and Haefliger, II.5.4). So it remains to show that `L(S)` has no closed geodesic `c` of length less than `2 pi`.

Suppose there is one. The open star of `b(Pi)` is the open ball of radius `pi/2` around `b(Pi)`, and the closed star is a spherical cone over a CAT(1) space, so it is CAT(1). `c` is not contained in a closed star, and wherever it enters an open star it runs through it on an arc of length exactly `pi`. The part of `L(S)` outside all open stars is `G`. By (1) `c` meets some open star. If it meets the open stars
of `b(Pi)` and `b(Pi')`, the two arcs of length `pi` overlap, so the open stars meet, so `Pi` and `Pi'` are comparable. Hence the cells whose open stars are met form a chain `Pi_1 < ... < Pi_r`. Each point of `c` lies in an open star of some `b(Pi_i)` or in `G`. In the first case it lies in a join of a part of some `G_(Pi_i)` with a simplex on vertices among `b(Pi_1), ..., b(Pi_r)`, so in the closed star of
`b(Pi_r)`. So the part of `c` outside the closed star of `b(Pi_r)` lies in `G`. The closed star of `b(Pi_r)` meets `G` exactly in `G_(Pi_r)`. So this part consists of open arcs in `G` with ends in `G_(Pi_r)`, and they have length less than `pi`, because `c` has an arc of length `pi` in the open star of `b(Pi_r)`. By (2) there are none. So `c` lies in the closed star of `b(Pi_r)`, a contradiction. QED

**The complexes `R_T(c)`.** It is enough to look at sets `T` that contain two of the `e_i` and all of `f_3, ..., f_n`. Indeed, every other `T` that occurs is contained in one of these, `T^+`; `R_T(c)` is the link in `R_(T^+)(c)` of a simplex with vertex set `T^+ - T`, also as a metric complex if `T` contains two of the `e_i`; and if it contains at most one, it is a link of a simplex with a vertex
among the `e_i`. So we want: `R_T(c)` is a sphere, it is CAT(1) for both values of `theta`, and the links of its vertices of type `e_i` are flag complexes.

So let `T = {e_i, e_j, f_3, ..., f_n}`, `c = (phi, delta)`, and let `y` be the vertex of `delta` whose color is the third one, `k`. The involutions `e_i` and `e_j` move across the two sides of `delta` at `y`. Every triangle at `y` contributes an edge of length `theta >= pi/4`. The point `b(Pi)` for a simplex `Pi` of a link in `J` stands for the vertex of type `f_j` that belongs to the simplex `sigma_j` of `J` in question.
There are four cases.

*Case 1: `y` is not in the boundary of `Sigma_phi`.* The triangles around `y` form a circle of 16 edges, and `phi` stays in it. The moves `f_j` change `phi` above `sigma_(d+1)` only, where `d + 1 <= 2`. So `R_T(c)` is the join of a circle of length `16 theta >= 2 pi` and the all-right complex of chains of simplices of `J` that contain `sigma_2` properly. That is the barycentric subdivision of the link of `sigma_2`, a sphere and a flag complex.

*Case 2: `y` is the inner vertex of the i-side of a `Sigma_e` or of the A-side of a `Sigma_w`.* The vertex `w` and the triangle `sigma_2` are the same for all chambers of the orbit, and `sigma_1` can be each of the two edges of `sigma_2` at `w`, at least one of which is not in `K`. The two half-discs of triangles at `y` have at least 4 triangles each and form a circle of length at least `8 theta >= 2 pi`. As in Case 1, `R_T(c)` is the join
of this circle with a barycentric subdivision of the link of `sigma_2`.

*Case 3: `y` is the inner vertex of the B-side of a `Sigma_w`.* Now `w` and `sigma_1` are fixed, and `sigma_2, sigma_3, ...` run over all chains above `sigma_1`. Let `R` be the link of `sigma_1` in `J`, a combinatorial sphere of dimension `n - 2`. Each vertex of `R`, that is each choice of `sigma_2`, gives a half-disc of triangles at `y`, so an arc of length at least `4 theta >= pi`. All these arcs have the same two ends `l` and `r`, the
two edges of the B-side at `y`. So `R_T(c) = L(S)`, where `S` is the suspension of `R` with the vertices `l` and `r`, the edges `l r` through the vertices of `R`, and the suspensions of the simplices of `R` of positive dimension as cells of dimension at least 2. (1) holds, since a closed geodesic of `G` contains at least two edges. (2) holds, since a path that leaves `G_Pi` and returns to it
contains a whole edge outside `G_Pi`, of length at least `pi`.

*Case 4: `y` is a copy of a vertex `w` of `K`*, that is, a vertex of `D^m`, an end of a K-side `m` of `Sigma_e`, or the point `i^m` of `Sigma_w`. The number `m` is the same in the whole orbit, and so is `w`. The flags in the orbit are all flags whose smallest simplex contains `w`; they correspond to the chains `Pi_0 < Pi_1 < Pi_2 < ...` of simplices of `S_w` where `dim Pi_i = i`, if an edge `Pi_1` of `G_0` stands for the
two chains with `Pi_0 < Pi_1`, and a vertex `Pi_0` of `G_0` is allowed. An edge of `S_w` that belongs to `G_0` gives one triangle, `D^m` in `Sigma_t`, so one edge of length `theta`. An edge `Pi_1 = p p'` that does not belong to `G_0` gives the corner of a surface for `p` and one for `p'`: for `p` in `G_0`, which is an edge `e` of `K` at `w`, the corner of `Sigma_e` between the K-side `m` and the i-side; for `p` not in `G_0` the
corner of `Sigma_w` between the B-side and the A-side. In both cases the first of the two sides points to `p`, the second belongs to `Pi_1`, and there are at least 4 triangles between them. So `Pi_1` gives an arc of length at least `8 theta >= 2 pi`. This shows `R_T(c) = L(S_w)`, with 1-skeleton `G` whose edges have length `theta` in `G_0` and at least `2 pi` outside `G_0`.

(1) holds: a closed geodesic of `G` either contains an edge outside `G_0`, or it is in `G_0` and has at least 8 edges. (2): let a geodesic path of length less than `pi` have its ends in `G_Pi`, and suppose it leaves `G_Pi`. Then it contains a geodesic path from a vertex `p` of `Pi` to a vertex `p'` of `Pi` that consists of whole edges which are not in `Pi`. As it is shorter than `pi`, these are edges of `G_0`, at most three. So
`p` and `p'` are in `G_0`. If `p = p'`, we have a cycle in `G_0` with at most three edges. If `p != p'`, the edge `p p'` of `Pi` belongs to `G_0`, since `G_0` is full, and it is not in the path; we have a cycle in `G_0` with at most four edges. Both are impossible.

In all cases `R_T(c)` is a sphere: it is a subdivision of a join or suspension of spheres, or of `S_w`. In all cases it is CAT(1), and the links of the vertices of type `e_i` are flag complexes, by Lemma 3 or directly.

**Result.** `X` can be divided into compact convex hyperbolic polytopes, compatibly with its faces, so `P` is a complex of hyperbolic polytopes. All spaces of directions are PL spheres and CAT(1). So `P` is a closed PL `n`-manifold with a piecewise hyperbolic metric of curvature `<= -1`. We replace `P` by the component that contains the copy of `K` found in the next step.

## Step 6. K is locally convex in P

Consider the triangles `D x (phi, D^1)` in `P`, where `D` is the triangle in `X` from Lemma 1 (d) and `phi` runs over the flags with `d = 2`. For flags with the same `tau = t` these triangles are the same in `P`, since they are related by the moves `f_j`, and `D` lies on faces of all types `f_j`. So we get one triangle for every `t` in `K`. The points of `P` on it over the inner points of the side `s_i` belong to the orbit of `(phi, D^1)` under
`e_i, f_3, ..., f_n`. This orbit consists of all flags with a chain above `e = t - w_i`, at K-side 1, so it depends only on `e`. In the same way, by Case 4, the vertex `w` gives one point. So the triangles form a copy of `K` with its metric.

*Locally convex.* We have to see that for each point of `K` the space of directions of `K` is embedded in that of `P` so that points at distance at least `pi` in the first have distance at least `pi` in the second, and shorter distances are preserved (Bridson and Haefliger, II.4.14).

At a vertex `w` this is `G_0` in `L(S_w)`. Let `c` be a geodesic of length less than `pi` between two points of `G_0`. The points of `G` are outside the open stars of all `b(Pi)`, so if `c` met such a star, it would contain an arc of length `pi`. So `c` lies in `G`, and as edges outside `G_0` have length at least `2 pi`, it lies in `G_0`. At an inner point of an edge `e` it is the suspension of the set of
vertices `u_i` in the suspension of the barycentric subdivision of `S_e`, all-right. Two different vertices of `S_e` are not adjacent in the barycentric subdivision, so they have distance at least `pi` in it. At inner points of triangles there is nothing to show.

So the inclusion of `K` in `P` is a local isometric embedding into a locally CAT(-1) space. It lifts to an isometric embedding of universal covers, and `pi_1(K)` is a quasiconvex subgroup of `pi_1(P)`.

## Step 7. P is smooth

For `n <= 7` every PL `n`-manifold has a smooth structure. In general we argue as follows; we may assume `n >= 5`.

Let `Q = D x [0, 1)^(n-2)`, a smooth manifold with corners, with coordinates `y_3, ..., y_n` on the second factor. Give the face `s_i x [0,1)^(n-2)` the type `e_i` and the face `y_j = 0` the type `f_j`. For a set `T` of types the intersection `Q_T` of the faces with types in `T` is empty if `T` contains `e_0, e_1, e_2`, and contractible otherwise. Let `V = (Q x Ch)/~`, with the same gluing as for `P`. By Step 5 `V` is a PL manifold without boundary. It has a
deformation retraction, `y -> s y` for `0 <= s <= 1`, to the 2-dimensional complex `y = 0`. The obstructions against a smooth structure on `V` lie in `H^(i+1)(V; pi_i(PL/O))`; the coefficients vanish for `i <= 6` and the cohomology vanishes above degree 2. So `V` is smoothable.

There is a smooth map `g : X -> Q` such that `g^(-1)(Q_a)` is the union of the faces of type `a`, for every type `a`, and `g` is a product with respect to collars near the faces: construct it on the strata of `X`, beginning with the smallest ones; this is possible because each `Q_T` is contractible, and where it is empty, the stratum of `X` is empty, by Lemma 1 (c). Choose an embedding of the form `(g, h) : X -> Q x R^m`, where `h` is smooth and is constant in the collar
directions near the faces. `X` has a normal vector bundle `nu` in `Q x R^m` and a tubular neighborhood that is a product near the faces, so that it is compatible with the faces.

The map `V -> Q` that forgets the chamber has the preimage of `X` in `V x R^m` equal to `P`, and the preimage of the tubular neighborhood is an open neighborhood `E` of `P`, homeomorphic to the total space of the pull-back of `nu` to `P` under `P -> X`. As an open subset of `V x R^m`, `E` has a smooth structure. Let `xi` be a vector bundle over `X` such that `nu + xi` is trivial of rank `M`. Then `P x R^M` is the total space of a vector
bundle over `E`, so it has a smooth structure. By the product structure theorem of Kirby and Siebenmann (*Foundational Essays*, Essay I, Section 5) the topological manifold `P` has a smooth structure, as `n >= 5`. We do not claim that it is compatible with the PL structure.

## Step 8. The universal cover

The universal cover of `P` is a CAT(-1) complex of hyperbolic polytopes with finitely many shapes and a PL manifold, and all links of vertices are PL spheres. By a theorem of Davis and Januszkiewicz (*Hyperbolization of polyhedra*, J. Differential Geom. 34 (1991), Section 3; stated for complexes of this kind in M. W. Davis, *The Geometry and Topology of Coxeter Groups*, Theorem I.8.4 (iii)) its compactification by the boundary at infinity is homeomorphic to
the `n`-ball, with the boundary `S^(n-1)`. `pi_1(P)` acts on it freely and cocompactly, so it is hyperbolic with this Gromov boundary. QED
