---
rg: 2
id: op-kalai-equality-up-to-dimension-four-proof
kind: route
title: If the count is exact, every face of the belt is seen in the projection and the corner at an end of the edge is forced; the body can then be read off
target: op-kalai-equality-up-to-dimension-four
requires: [op-kalai-up-to-dimension-four]
---
**Notation.** As in [[op-kalai-up-to-dimension-four-proof]], called [K4] here: `P = -P` is a polytope with interior points in `R^d`, faces are nonempty, `f(P)` is their number, `P` counted. A proper face never contains `x` and `-x`. For faces `G, F` let `G ∨ F` be the smallest face that contains both. "Adjacent" means joined by an edge of `P`. If two vertices of a face are adjacent, then the segment between them is an edge of this face. The class of Hanner polytopes and the number `f` do not change if `P` is replaced by the polar body `P°`.

## 0. Dimensions up to 3

For `d <= 2` this is clear: a centrally symmetric polygon with 9 faces has 4 vertices, so it is a parallelogram. Let `d = 3` and `f(P) = 27`. A 3-dimensional polytope with `e` edges has `2e + 3` faces, so `e = 12`, and the numbers of vertices and of facets have the sum 14. Both are even and at least 6 (the polar body has at least 6 vertices too). So one of them is 6. If `P` has 6 vertices, they are `±v_1, ±v_2, ±v_3` with independent `v_i`, and `P` is a linear image of the octahedron. If `P` has 6 facets, this holds for `P°`, and `P` is a linear image of the cube.

From now on `d = 4` and `f(P) = 81`.

## 1. An exact count

Let `F` be a vertex or an edge of `P`, `c` its midpoint, `π` the projection along `Rc`, `P' = π(P)`, and `n(F)` the number of proper faces that contain `F` (called `q` in [K4]). For a face `K` of `P'` we call the face `P ∩ π^{-1}(K)` of `P` the *lift* of `K`, and we say that a face of `P` is *seen* if it is a lift. In [K4], Lemma 1, three disjoint families of faces are found: `f(F)·n(F)` faces that meet `F` and not `-F`, their opposites, and the `f(P')` lifts, which meet both or neither of `F, -F`. By [K4], `f(P') >= 27`. So `f(F)·n(F) <= 27`. If `f(F)·n(F) = 27`, then `f(P') = 27`, and there are no other faces. This means:

- **(E1)** For a face `A` of `F` and a proper face `B` that contains `F` there is exactly one face `G` with `G ∩ F = A` and `G ∨ F = B`.
- **(E2)** If a face `G` meets `F` and not `-F`, then `G ∨ F ≠ P`.
- **(E3)** Every face that meets both or neither of `F, -F` is seen.

The inequality `f(F)·n(F) <= 27` holds for the vertices and edges of `P` and of `P°`. As in [K4], Section 2, it says: every edge of `P` lies in 3 or 4 facets, every 2-dimensional face has 3 or 4 vertices, and every facet and every vertex figure has at most 12 edges.

## 2. `P` or `P°` has an edge that lies in four facets

Suppose not. Then every edge of `P` lies in exactly three facets, and every 2-dimensional face of `P` is a triangle, and the same holds for `P°`.

*Suppose first that every facet of `P` and of `P°` has at most 11 edges.* Then (2), (3), (4) and (5) in Section 2 of [K4] hold, since they are derived from exactly these properties. So `81 = 1 + 6f_0 + 2n_5`, and `f_0 = f_3`. By the first paragraph of Section 3 there, `n_5 >= 6`. So `6f_0 <= 68`, and `f_0`, an even number that is at least 8, is 8 or 10. Both are excluded in Section 3 there: for `f_0 = 8` there is an edge in four facets, and for `f_0 = f_3 = 10` the last paragraph gives a contradiction.

*So `P` or `P°`, say `P`, has a facet `B` with 12 edges.* It has only triangles, so it has 6 vertices, 8 triangles and `f(B) = 27`. Let `H` be the hyperplane through 0 parallel to `B`, and `Q = P ∩ H`. The faces of `B`, the faces of `-B` and the faces that meet `H` are disjoint families. So at most 27 faces meet `H`. For a face `K` of `Q` let `G(K)` be the smallest face of `P` that contains `K`. Then `K = G(K) ∩ H`, since a relative inner point of `K` is also a relative inner point of `G(K)` and of `G(K) ∩ H`, and both `K` and `G(K) ∩ H` are faces of `Q`. So different `K` give different `G(K)`. As `f(Q) >= 27`, we get `f(Q) = 27`, every face of `P` is in one of the three families, and every face that meets `H` is some `G(K)`.

No vertex `w` of `P` lies in `H`: otherwise some edge `[w,r]` has `r` outside `H`, since `P` does not lie in `H`; it meets `H` only in `w`, and `G({w}) = {w}`, so this edge is not of the form `G(K)`. So all vertices of `P` lie in `B` or `-B`. So a facet `C` other than `±B` has vertices on both sides of `H`. So `C ∩ H` has dimension 2 and is a facet of `Q`, and `C = G(C ∩ H)`, so different `C` give different facets of `Q`. By Section 0, `Q` has at most 8 facets. Each of the 8 triangles of `B` lies in exactly one facet other than `B`. This facet is not `-B`, and it meets `B` only in this triangle. So these are 8 different facets, and they are all facets except `±B`. So `Q` has 8 facets, and is an octahedron. By symmetry each of the 8 facets `C` also contains exactly one triangle of `-B`. So `C` has six vertices, three in `B` and three in `-B`, and only triangles as faces. So it has 12 edges, and 6 of them cross `H`. So `C ∩ H` has 6 vertices. But it is a triangle, a contradiction.

## 3. An edge in four facets

We replace `P` by `P°` if necessary, and let `F = [p,q]` be an edge that lies in exactly four facets. The proper faces that contain `F` are `F`, four 2-dimensional faces `T_1, …, T_4` and four facets `B_1, …, B_4`, with `T_i` and `T_{i+1}` in `B_i` (indices modulo 4). So `f(F)·n(F) = 3·9 = 27`, and (E1), (E2), (E3) hold. By Section 0, `P'` is a linear image of the cube or of the octahedron. As `p + q` lies in `Rc`, we have

    π(p) = π(-q) =: u,     π(q) = π(-p) = -u.

Here `u ≠ 0`: otherwise `p` and `q` would lie on the line `Rc`, and as `c` is between them, one of them would be outside `P`, since `c` lies in the boundary.

Let `r_i` be the vertex of `T_i` next to `p` and different from `q`, and `t_i` the one next to `q` and different from `p`. So `T_i` is the triangle `p, q, r_i = t_i` or the quadrilateral `p, q, t_i, r_i`. Two different `T_i` have only `F` in common, so the `r_i` are different, and so are the `t_i`.

**(a)** *`p` lies in exactly three edges of `B_i`.* Let `δ` be their number. The faces of `B_i` that contain `p` and not `q`, and that lie neither in `T_i` nor in `T_{i+1}`, are `δ - 3` edges and `δ - 2` faces of dimension 2. For each of them `G ∩ F = p` and `G ∨ F = B_i`. By (E1), `2δ - 5 = 1`.

**(b)** *The vertices adjacent to `p` are `q, r_1, …, r_4` and possibly `-q`.* Let `[p,r]` be an edge with `r ≠ ±q`. As `r ≠ -p`, it meets `F` and not `-F`. By (E2) its join with `F` is some `T_i` or some `B_i`. In the first case `r = r_i`. The second is impossible: by (a) the only face `G` with `G ∩ F = p` and `G ∨ F = B_i` has dimension 2.

**(c)** *A facet that contains `p` and not `q` contains `-q`.* Its join with `F` is `P`. So by (E2) it meets `-F`, and it does not contain `-p`.

By symmetry the same holds for `q`: it is adjacent to `p, t_1, …, t_4` and possibly `-p`, and a facet that contains `q` and not `p` contains `-p`. Since `-P = P`, the vertex `-q` is adjacent to `-p, -t_1, …, -t_4` and possibly `p`.

**(d)** *A vertex of `P'` other than `±u` is the image of exactly one vertex of `P`, which is its lift, and this gives a bijection between the vertices of `P'` other than `±u` and the vertices of `P` other than `±p, ±q`.* The lift of a vertex `w' ≠ ±u` lies on a line, so it is a vertex or an edge. If it were an edge, its ends would be different from `±p, ±q`, so they would meet neither `F` nor `-F`, and by (E3) an end would be the lift of its image `w'`, a contradiction. Conversely a vertex `y ≠ ±p, ±q` of `P` is seen, so it is the lift of its image, which is a vertex of `P'` and is not `±u`, because the lifts of `±u`, if these are vertices, contain `p` or `-p`.

We denote a vertex of `P` as in (d) and its image by the same letter.

**(e)** *An edge of `P` that contains none of `±p, ±q` is the lift of an edge of `P'`.* It meets neither `F` nor `-F`. So it is the lift of a face `K`, and `K` is not a vertex by (d).

**(f)** *`[p,-q]` is an edge of `P` if and only if `u` is a vertex of `P'`.* If it is an edge, it meets `F` and `-F`, so it is the lift of its image `{u}`. If `u` is a vertex, its lift is a face that contains `p` and `-q` and lies on a line.

### Case 1: `[p,-q]` is an edge

Then `u` is a vertex of `P'`. If `P'` is an octahedron, then by (d) `P` has `4 + 4 = 8` vertices. So `P` is the convex hull of `±v_1, …, ±v_4` with independent `v_i`, a linear image of the cross-polytope.

Let `P'` be a cube. Let `a_1, a_2, a_3` be the vertices of `P'` adjacent to `u`, and `b_{ij}` the fourth vertex of the square `K_{ij}` that contains `u, a_i, a_j`. The lift of the edge `[u,a_i]` is a face with the vertices `p, -q, a_i`. So `a_i` is adjacent to `p` and to `-q`. By (b), `p` is adjacent to only four vertices different from `±q`, three of them are the `a_i`, so `p` is adjacent to at most one of `b_{12}, b_{13}, b_{23}`. The same holds for `-q`. The lift of `K_{ij}` has dimension 3 and the vertices `p, -q, a_i, a_j, b_{ij}`. By (e), `a_i` and `a_j` are not adjacent. The vertex `b_{ij}` lies in at least three edges of this lift, so it is adjacent to `p` or to `-q`. So one of `p, -q` is adjacent to two of the three `b_{ij}`, a contradiction.

### Case 2: `[p,-q]` is not an edge

Then `u` is not a vertex of `P'`.

**(g)** *Every facet of `P` contains one of `±p, ±q`.* A facet without these is the lift of a 2-dimensional face `K` of `P'`, by (E3). By (d) it has as many vertices as `K`, so `K` is a quadrilateral and the facet is a tetrahedron. Two of its edges are mapped to the diagonals of `K`, against (e). In the same way the lift of an edge of `P'` that does not contain `±u` is an edge.

The vertex figure `X` of `p` has the vertices `q, r_1, …, r_4` (we write a vertex adjacent to `p` for the corresponding vertex of `X`). The facets `B_i` give the triangles `q, r_i, r_{i+1}`, by (a). So the other faces of `X` fill the 4-cycle `r_1 r_2 r_3 r_4` without a further vertex: they are one quadrilateral, or two triangles. They belong to the facets that contain `p` and not `q`; by (c) these are the facets that contain `p` and `-q`.

**Case 2a: one quadrilateral.** Then exactly one facet `G` contains `p` and `-q`, and it contains `r_1, …, r_4`. The facets that contain `q` and `-p` are the opposites of those that contain `-q` and `p`. So `-G` is the only one, and the vertex figure of `q` is also of this kind, so `t_1, …, t_4` lie in `-G`. As `G` and `-G` have no common point, `r_i ≠ t_i`, and `T_i` is a quadrilateral.

*`P'` is a cube.* By (E3), `G` is the lift of a face `K` of `P'`. Since `G` contains `p` and `-q`, `K` has dimension 2. It has the four vertices `r_1, …, r_4` (`r_i ≠ -q`, since `[p,-q]` is not an edge). So `P'` is a cube, and the vertices of `P'` are those of `K` and of `-K`. So `G` has the vertices `p, -q, r_1, …, r_4`, and every vertex of `P` lies in `G` or `-G`.

*`G` is an octahedron.* In `G` the vertex `p` is adjacent to `r_1, …, r_4`, and `-q` is adjacent to `-t_1, …, -t_4`, which are vertices of `G` other than `p` and `-q` (`t_i ≠ -p`, since `[p,-q]` is not an edge), so they are `r_1, …, r_4` in some order.

No side `S` of `K` contains `u` or `-u`. The point `-u` lies in `-K`, which is disjoint from `K`. If `u` were in `S`, then the lift of `S` would be a face of dimension 2 that contains `p` and `-q`. It lies in two facets, and both would contain `p` and `-q`; but `G` is the only such facet.

So, by (e) and (g), the edges of `G` that contain neither `p` nor `-q` are the lifts of the four sides of `K`. So `G` has 6 vertices, 12 edges and 8 faces. So all its faces are triangles, and it is the double pyramid with the tips `p, -q` over the 4-cycle formed by the sides of `K`. The faces of `G` at `p` are the triangles `p, r_i, r_{i+1}`.

*The other facets.* `B_i ∩ G` is a face that contains `p, r_i, r_{i+1}`, so it is this triangle, and `B_i ∩ (-G)` is the triangle `q, t_i, t_{i+1}`. So `B_i` has exactly these six vertices. By (c) and (g) the facets of `P` are `±G`, `±B_1, …, ±B_4`. The segment `[r_i,t_i]` is an edge of `T_i`. By (e) it is the lift of one of the four edges of the cube `P'` that join `K` with `-K`. So `t_i = ρ(r_i)`, where `ρ` is the bijection from the vertices of `K` to those of `-K` given by these four edges. Put `ρ(p) = q` and `ρ(-q) = -p`. Then `ρ` is a bijection from the vertices of `G` to those of `-G`. The facet `B_i` has the vertices `p, r_i, r_{i+1}` and their images under `ρ`. The facet `-B_i` has the vertices `-q, -t_i, -t_{i+1}`, which form a triangle of `G`, and `-p, -r_i, -r_{i+1}`; since `[-t_i,-r_i]` is an edge, these are the images under `ρ`. So each vertex of `P` lies in the same facets as the corresponding vertex of the prism `G × [0,1]`. So `P` has the face lattice of the prism over the octahedron.

**Case 2b: two triangles.** We number so that they are `r_1 r_2 r_3` and `r_3 r_4 r_1`, and write `w_1 = r_1`, `w_2 = r_3`. Let `G_1` contain `p, r_1, r_2, r_3, -q` and `G_2` contain `p, r_3, r_4, r_1, -q`. The face `W = G_1 ∩ G_2` has dimension 2 and contains `p, w_1, w_2, -q`. It has at most four vertices, and `p` is adjacent to `w_1` and `w_2`. So `W` is the quadrilateral `p, w_1, -q, w_2` in this order. So `-q` is adjacent to `w_1` and `w_2`, and `q` is adjacent to `-w_1` and `-w_2`. As `-w_1, -w_2` are not `±p`, they are two of the `t_i`.

The face `T_2` lies in `B_1`, which contains `w_1 = r_1`, and in `B_2`, which contains `w_2 = r_3`. So `t_2` is neither `-w_1` nor `-w_2`. For the same reason `t_4` is neither, since `T_4` lies in `B_3` and `B_4`. And `t_1 ≠ -w_1`, `t_3 ≠ -w_2`. So `t_1 = -w_2` and `t_3 = -w_1`. As `w_1` and `w_2` lie in `W`, they are not opposite. So

    T_1 = p, q, -w_2, w_1   and   T_3 = p, q, -w_1, w_2   (in this order) are quadrilaterals.

*`P'` is an octahedron.* `W` meets `F` and `-F`. So by (E3) it is the lift of a face of `P'`, and this is an edge with the ends `w_1, w_2`. The segment `[w_1,-w_2]` is an edge of `T_1`, so by (e) it is also an edge of `P'`. In a cube a vertex `w_1` is not adjacent to both `w_2` and `-w_2`.

*The rest.* So the vertices of `P'` are `±w_1, ±w_2, ±w_3`, and `P` has the ten vertices `±p, ±q, ±w_1, ±w_2, ±w_3`. The facets `G_1, G_2` are the lifts of the two triangles of `P'` that contain the edge `[w_1,w_2]`. We name `w_3` so that `G_1` has the vertices `p, -q, w_1, w_2, w_3` and `G_2` has the vertices `p, -q, w_1, w_2, -w_3`. So `r_2 = w_3`, `r_4 = -w_3`, and `G_1, G_2` are the pyramids over `W` with the tips `w_3` and `-w_3`. So `-q` is adjacent to `±w_3`, and `q` also. So `[q,w_3]` is an edge of `T_2`, and `T_2` is the triangle `p, q, w_3`. In the same way `T_4` is the triangle `p, q, -w_3`. The facet `B_1` contains `T_1` and `T_2`, that is, `p, q, w_1, -w_2, w_3`; the other vertices of `P` are opposite to these. So `B_1` is the pyramid over `T_1` with the tip `w_3`. In the same way `B_2, B_3, B_4` are the pyramids over `T_3, T_3, T_1` with the tips `w_3, -w_3, -w_3`. By (c) and (g) the facets of `P` are `±B_1, …, ±B_4, ±G_1, ±G_2`.

*The linear shape.* The quadrilaterals `W, T_1, T_3` are convex, so their diagonals meet in inner points: `[p,-q]` and `[w_1,w_2]`, `[p,-w_2]` and `[q,w_1]`, `[p,-w_1]` and `[q,w_2]`. This gives three linear relations

    s p - (1-s) q = s' w_1 + (1-s') w_2,
    s p - (1-s) w_2 = s' q + (1-s') w_1,
    s p - (1-s) w_1 = s' q + (1-s') w_2

with numbers `s, s'` between 0 and 1 that may differ from line to line. The ten vertices span `R^4`, so `p, q, w_1, w_2` span at least three dimensions, and the three relations are multiples of one relation `αp = βq + γw_1 + εw_2` with positive coefficients. The first line gives `α + β = γ + ε`, the second `α + ε = β + γ`, the third `α + γ = β + ε`. So all four are equal, and `p = q + w_1 + w_2`. So the linear map with `q -> (1,1,-1)`, `w_1 -> (1,-1,1)`, `w_2 -> (-1,1,1)` maps `p` to `(1,1,1)`, and `±p, ±q, ±w_1, ±w_2` to the eight vertices of the cube. The vector `w_3` is not in the span of these. So `P`, the convex hull of these eight points and `±w_3`, is a linear image of the double pyramid over the cube.

## 4. The end

By Section 3, for `P` or for `P°` one of the following holds: it is a linear image of the cross-polytope; it is a linear image of the double pyramid over the cube; or it has the face lattice of the prism over the octahedron. In the last case let `P_1` be its polar body. It has the face lattice of the double pyramid over the cube, so it has 10 vertices and an edge that lies in four facets (each edge of the cube). We apply Section 3 to `P_1` and this edge. Case 1 gives 8 vertices and Case 2a gives 12, so we are in Case 2b, and `P_1` is a linear image of the double pyramid over the cube. The polar bodies of the cross-polytope and of the double pyramid over the cube are the cube and the prism over the octahedron. So in all cases `P` is a linear image of one of the four Hanner polytopes. ∎
