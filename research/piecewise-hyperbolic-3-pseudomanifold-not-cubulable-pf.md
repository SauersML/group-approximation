---
rg: 2
id: piecewise-hyperbolic-3-pseudomanifold-not-cubulable-pf
kind: route
title: The pattern of the higher-dimensional construction in dimension 3, with closed surfaces around the links of the complex in the place of spheres
target: piecewise-hyperbolic-3-pseudomanifold-not-cubulable
requires:
  - triangle-complexes-in-closed-cat-minus-one-manifolds
  - large-links-do-not-give-riemannian-metrics
---

We use the proof, not only the statement, of `triangle-complexes-in-closed-cat-minus-one-manifolds`. It is in the route `triangle-complexes-in-closed-cat-minus-one-manifolds-pf`; "Step" and "Case" refer to that text, and the notation is the same. There `n >= 4`. Now `n = 3`, and the types are `e_0, e_1, e_2, f_3`.

## Theorem 1

**Step 1 for n = 3.** Lemma 1 and its proof hold as they stand: the form on the lattice with the basis `e_0, e_1, e_2, f_3` has signature `(3, 1)`, its conjugate is positive definite, and `n >= 4` is not used. So there is a compact hyperbolic 3-manifold with corners `X` that contains the triangle `D` with three angles `pi/4` in a face of type `f_3`. A point of `X` lies on at most two faces of the types `e_i`, so on at most three faces.

**Step 2 for n = 3.** Here spheres are not enough, since a graph need not embed in the 2-sphere.

**Lemma 2'.** There is a finite simplicial complex `J` of dimension 3 that contains `K` as a full subcomplex, such that every simplex of `J` lies in a simplex with a vertex in `K`, and the link of every vertex `w` of `K` in `J` is a triangulated connected closed orientable surface `S_w` that contains `Lk_K(w)` as a full subcomplex.

*Proof.* For every triangle `t` of `K` take two new vertices `a_t` and `b_t`. Let `e` be an edge of `K`, let `t_1, ..., t_k` be the triangles that contain it, and `u_1, ..., u_k` their third vertices. Let `S_e` be an oriented circle that contains the paths `a_(t_i), u_i, b_(t_i)` for `i = 1, ..., k`, all in the direction from `a` to `b`, one after the other, where each `b_(t_i)` is joined to the next `a`
(for `k = 1` to `a_(t_1)`) by a path with at least one new inner vertex. So the stars of the `u_i` in `S_e` are disjoint, no two `u_i` are adjacent, and `a_t` and `b_t` are not adjacent.

Let `w` be a vertex of `K`. For an edge `e = wu` let `B_e = u * S_e`, a disc with the inner vertex `u`. Let `e = wu` and `e' = wu'` be two edges at `w`. If they lie in a triangle `t` of `K`, the common vertices of `B_e` and `B_e'` are `u, u', a_t, b_t`, because `Lk_K(w)` has no cycle of length 3, and the discs meet exactly in the two triangles `u u' a_t` and `u u' b_t`. Otherwise they have at most one common vertex, a vertex of `K`,
because `Lk_K(w)` has no cycle of length 4. Let `W_w` be the union of all `B_e`. It is a compact surface with boundary:

- the link of a vertex `u` of `Lk_K(w)` in `W_w` is the circle `S_e`, `e = wu`, since the triangles at `u` in any other `B_e'` are the two just named, which are in `B_e`;
- `a_t` lies in `B_e` and `B_e'` for the two edges `e = wu`, `e' = wu'` of `t` at `w`, and in no other disc; its link is the path `x, u, u', x'`, where `x` and `x'` are the other neighbors of `a_t` in `S_e` and in `S_e'`; the same holds for `b_t`;
- a new vertex of `S_e` lies only in `B_e`, and its link is a path with the middle vertex `u`.

So the boundary of `W_w` consists of the edges of the `S_e` that contain no vertex of `K`, and it is a full subcomplex of `W_w`: an edge of `W_w` with both ends in the boundary contains no vertex of `K`, so it lies in some `S_e`, and it is in the boundary; and every triangle of `W_w` contains a vertex of `K`. Every component of `W_w` has nonempty boundary.

*`W_w` is orientable.* The ends `u` and `u'` of an edge of `Lk_K(w)` have different colors, since they are adjacent in `K`. Give `B_e`, for `e = wu`, the orientation in which its boundary is `S_e` if `u` has the smaller one of the two colors that occur in `Lk_K(w)`, and the opposite one otherwise. On the common quadrilateral of `B_e` and `B_e'` the circle `S_e` runs from `a_t` over `u'` to `b_t`, so it gives the triangle `u, a_t, u'` in this order;
`S_e'` runs from `a_t` over `u` to `b_t` and gives `u', a_t, u`, the opposite orientation. As exactly one of the two orientations is reversed, they agree.

Let `N` be a 2-sphere with as many open discs removed as `W_w` has boundary circles, triangulated so that its boundary is a full subcomplex isomorphic to the boundary of `W_w` and all other vertices are new. Such a triangulation exists by (i) and (ii) in Step 2. Glue `N` to `W_w` along the boundary, so that the orientations match. This gives a connected closed orientable surface `S_w`. It is a simplicial complex, because the common boundary is full on both sides.
The star of a vertex `u` of `Lk_K(w)` in `S_w` is `B_e = u * S_e`. `Lk_K(w)` is full in `S_w`: an edge of `S_w` between two vertices of `K` lies in some `B_e`, and it is `u u_i`, as no two `u_i` are adjacent; and no triangle of `S_w` has three vertices in `K`, for the same reason.

Let `J` be the union of the cones `w * S_w` over all vertices `w` of `K`. For an edge `e = ww'` of `K` the star of `w'` in `S_w` is `w' * S_e`, and the star of `w` in `S_w'` is `w * S_e`, so the cones fit together and the link of `w` in `J` is `S_w`. That `K` is full in `J` follows as in Step 2. QED

**Steps 3 and 4 for n = 3.** The surfaces `Sigma_e`, `Sigma_w`, `Sigma_t` do not depend on `n`. A flag is a chain `sigma_d < ... < sigma_3` with `sigma_d` in `K` and `sigma_(d+1)` not in `K`. The involution `f_3` replaces `sigma_3` by the other 3-simplex that contains `sigma_2`. There is exactly one: `sigma_2` contains a vertex `w` of `K`, and the opposite edge lies in exactly two triangles of the closed surface `S_w`.
The involutions `e_i` replace `sigma_1` or `sigma_2` inside the fixed simplex `sigma_3`, so for them nothing changes. This defines `P = (X x Ch)/~`.

**Step 5 for n = 3.** Lemma 3 is about finite regular cell complexes; it does not ask for a sphere. We go through the four cases, with `T = {e_i, e_j, f_3}`.

*Cases 1 and 2.* `R_T(c)` is the join of a circle of length at least `2 pi` and the link of `sigma_2` in `J`, which consists of two points. So it is a 2-sphere, and it is CAT(1).

*Case 3.* `R` is the link of `sigma_1` in `J`. One vertex of `sigma_1` is a vertex `w` of `K`, the other one is a vertex of `S_w`, and `R` is the link of this vertex in the closed surface `S_w`, so a circle. `R_T(c) = L(S)` for the suspension `S` of this circle, a 2-sphere, and it is CAT(1) by the argument given there.

*Case 4.* `R_T(c) = L(S_w)`, where the edges of the 1-skeleton have length `theta` in `G_0 = Lk_K(w)` and at least `2 pi` outside `G_0`. The proof that (1) and (2) of Lemma 3 hold uses only that `G_0` is full in `S_w` and has no cycle with fewer than 8 edges. So `R_T(c)` is CAT(1). It is a subdivision of `S_w`, so it is a connected closed orientable surface.

In all cases the links of the vertices of type `e_i` are flag complexes, so the reduction to these sets `T` in Step 5 is valid. The space of directions at a point of `P` that lies on faces of `X` with the set of types `T'` is the join of a sphere of dimension `2 - |T'|` with `R_(T')`. For `|T'| = 3` it is one of the surfaces above. For `|T'| <= 2` it is a 2-sphere, since `R_(T')` is then a circle, two points or empty; here we use that the link of a vertex in a closed surface is a circle.
All these spaces are CAT(1).

`X` can be divided into compact convex hyperbolic polyhedra, compatibly with its faces. So `P` is a finite complex of hyperbolic polyhedra, all links are CAT(1), and `P` is locally CAT(-1). All vertex links are connected closed orientable surfaces, so each component of `P` is a closed 3-pseudomanifold. We replace `P` by the component that contains `K`.

**Step 6 for n = 3.** The argument holds as it stands. At a vertex `w` it uses the metric on `L(S_w)` just described. At an inner point of an edge `e` the space of directions of `P` is the suspension of the barycentric subdivision of the circle `S_e` with edges of length `pi/2`, and the one of `K` is the suspension of the set of the `u_i`; two different `u_i` have distance at least `pi` in that circle. So `K` with its metric is locally convex in `P`, and `pi_1(K)` is a quasiconvex subgroup of `pi_1(P)`.
Steps 7 and 8 are about manifolds and are not used. This proves Theorem 1.

## Theorem 2

Let `K = K(Q, S)` be a complex as in part 2 of `large-links-do-not-give-riemannian-metrics`, for `s = 2 pi`, and `m` the order of the finite group `Q`. The vertices of `K` are three copies of `Q`; this is the coloring. Every vertex and every edge lies in a triangle, and cycles in the links have length at least `2 pi`, so at least 8 edges. By Theorem 1 there is a closed 3-pseudomanifold `P` that contains `K`, with a piecewise hyperbolic metric that is locally CAT(-1). `pi_1(P)` acts properly and cocompactly on the universal cover of `P`, a CAT(-1) space, so it is hyperbolic.

*1.* The universal cover of `K` is a contractible simplicial complex of dimension 2 on which `pi_1(K)` acts freely and cocompactly. By the route of the quoted claim, part 2, all vertex links are connected graphs whose first eigenvalue is above `0.54 > 1/2`. So `pi_1(K)` has property (T), by W. Ballmann and J. Swiatkowski, *On L^2-cohomology and property (T) for automorphism groups of polyhedral cell complexes*, Geom. Funct. Anal. 7 (1997), Corollary 1, or A. Zuk, C. R. Acad. Sci. Paris 323 (1996). It is infinite by part 3 of the same route. It is quasiconvex in `pi_1(P)` by Step 6.

*2.* This follows as in the proof of Corollary 1.4 of Manning and Ruffoni. A group with property (T) has a fixed point whenever it acts on a CAT(0) cube complex (Niblo and Reeves; Niblo and Roller; in general Cornulier), so an infinite one has no proper action. The Haagerup property passes to subgroups, and an infinite group with property (T) does not have it. If a subgroup `H` of finite index in `pi_1(P)` were RFRS, its intersection with `pi_1(K)` would be a nontrivial RFRS group, so it would have an infinite abelian quotient;
but it has property (T), so its abelian quotients are finite.

*3.* Let `w` be a vertex of `K` and `L` its link in `K`: a connected graph with `2m` vertices and `18m` edges, and without cycles of fewer than 8 edges. It lies in the connected closed orientable surface `S_w`. So the genus of `S_w` is at least the smallest genus `g` of a closed orientable surface in which `L` embeds. For an embedding in a surface of this genus all faces are open discs (a standard fact, due to J. W. T. Youngs), and each face has at least 8 sides, since `L` has no vertex of degree 1, so that the boundary walk of a face has no backtracking and contains a cycle. So there are at most `36m/8` faces, and
`2 - 2g <= 2m - 18m + 4.5m = -11.5 m`. So the genus of `S_w` is more than `5m`. By Step 5 every vertex link of `P` that is not a 2-sphere is one of the surfaces `S_w`, so it has genus more than `5m`.

For every closed 3-pseudomanifold the Euler characteristic is the sum of the genera of the vertex links: remove small open cones around the vertices; what is left is a compact 3-manifold `M` whose boundary is the union of the links, `chi(M) = chi(boundary)/2`, and gluing back a cone over a link of genus `g` adds `1 - (2 - 2g)`. In total a vertex contributes `(1 - g) + 1 - (2 - 2g) = g`. So `chi(P) > 5m`, as `P` contains `K`. There are such `K` with `m` as large as we like, since `Q = PSL_2(F_q)` for arbitrarily large primes `q`. QED
