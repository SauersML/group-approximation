---
rg: 2
id: closed-cat-minus-one-n-manifold-group-not-sofic-pf
kind: route
title: The arithmetic pieces for the triangle with angles pi/2, pi/5, pi/5 over the golden ratio, and the same pattern on the universal cover of the complex
target: closed-cat-minus-one-n-manifold-group-not-sofic
requires:
  - triangle-complexes-in-closed-cat-minus-one-manifolds
  - piecewise-hyperbolic-3-pseudomanifold-not-cubulable
  - torsion-free-nonsofic-hyperbolic-group
---

We use the proof of `triangle-complexes-in-closed-cat-minus-one-manifolds`, which is in the route `triangle-complexes-in-closed-cat-minus-one-manifolds-pf`. "Step", "Case" and "Lemma" refer to that text, and the notation is the same. We say what changes. `D` has the vertices `w_0, w_1, w_2` with the angles `pi/p_0 = pi/2`, `pi/p_1 = pi/p_2 = pi/5`, and `s_i` is the side opposite to `w_i`.

## 0. The universal cover of K

A cycle in the link of a vertex of color `i` has length at least `2 p_i * pi/p_i = 2 pi`. So `K` is locally CAT(-1), and its universal cover `K~` is CAT(-1). Let `G = pi_1(K)`. It acts on `K~` freely and preserves the colors that `K~` has from `K`.

`K~` is a locally finite simplicial complex. Edges of `K~` are local geodesics, so geodesics, so two edges with the same ends are equal. Two triangles with the same vertices then have the same edges; they are equal, since links have no double edges. The links of `K~` are those of `K`.

A simplex of `K~` has vertices of different colors. So an element of `G` that maps a simplex to itself fixes its vertices, and is 1.

The plan is to carry out Steps 2 to 4 for `K~` in place of `K`, compatibly with `G`, and to divide by `G`.

## 1. The piece X (Step 1)

Let `phi = (1 + sqrt 5)/2 = 2 cos(pi/5)`, `O = Z[phi]`, `sigma` its nontrivial automorphism, so `sigma(phi) = (1 - sqrt 5)/2`. In the definition of the lattice `L` replace the products of `e_0, e_1, e_2` by

`<e_1, e_2> = 0`,  `<e_0, e_1> = <e_0, e_2> = -phi`,

and keep `<v, v> = 2` for all basis vectors and 0 for all other products. So `<e_i, e_j> = -2 cos(pi/p_k)` for `{i, j, k} = {0, 1, 2}`. The Gram matrix of `e_0, e_1, e_2` has the determinant `8 - 4 phi^2 = 4 - 4 phi < 0`, and its 2 x 2 minors on the diagonal, `4 - phi^2` twice and 4, are positive. So it has signature `(2, 1)`. For the conjugate form the determinant is `4 - 4 sigma(phi) > 0`, and the minors are positive as well. So it is positive definite. Hence `L` has signature `(n, 1)` and its conjugate is positive definite, and the lines of `e_0, e_1, e_2` in the plane orthogonal to the `f_j` bound the triangle `D`.

*Two walls that meet.* Let `v` in `F_a` and `w` in `F_b` have hyperplanes that meet, `x = <v, w>` and `t = <a, b>`. As before `|x|` and `|sigma(x)|` are at most 2. The same holds for `t`, which is `2, -phi` or `0`. And `x - t` lies in `rO`. If it is not 0, its norm has absolute value at least `r^2 >= 25`, but it is at most 16. So `x = t`. Hence walls of the same type are equal or disjoint; walls of the types `e_i` and `e_j` that meet have the angle `pi/p_k` or `pi - pi/p_k`; all others are orthogonal. Three walls of the types `e_0, e_1, e_2` have no common point, because the determinant is negative. The rest of the proof of Lemma 1 does not change. So Lemma 1 holds with

(b') where faces of the types `e_i` and `e_j` meet, the dihedral angle is `pi/p_k` or `pi - pi/p_k`,

and with the angle `pi/p_k` at the vertex `w_k` of `D` in (d). In what follows `theta` is one of the two angles in (b'). So `theta >= pi/p_k >= pi/5`.

## 2. The thickening (Step 2)

The complexes `S_t`, `S_e` and `S_w` are chosen for one simplex in each orbit of `G` and carried to the others by `G`. This is possible, since `G` acts freely on the simplices. The links in `K~` are finite, so each choice is about a finite complex.

In Lemma 2 (and in Lemma 2' for `n = 3`) the condition that links have no cycles with fewer than 8 edges is used in two places.

- *Adjacent `u, u'` in `Lk(w)`.* It is used that they have no common neighbour. This holds here, since the links are bipartite, by the colors.
- *`u, u'` that are not adjacent.* It is used that `B_e` and `B_e'` have at most one common vertex. Here the links of vertices of color 0 may have cycles with 4 edges, and then there can be more. But the common vertices are the common neighbours of `u` and `u'` in `Lk(w)`: `u` is not in `B_e'` and `u'` is not in `B_e`, as they are not adjacent, and all other vertices of `B_e` belong only to `e` or to one triangle at `e`. The stars of these neighbours in `S_e` are disjoint, so no two of them are adjacent in `B_e`. So `B_e` and `B_e'` meet in a set of isolated vertices. After the halves near the `u_i` are cut off, the smaller balls of `e` and `e'` are disjoint. So `W_w` is a simplicial complex, a union of balls glued along disjoint discs as prescribed by the graph `Lk(w)`, as before.

So Lemma 2 holds for `K~`: there is a locally finite simplicial complex `J~` with an action of `G` that contains `K~` as a full subcomplex, such that the link of every vertex of `K~` in `J~` is a combinatorial `(n-1)`-sphere (for `n = 3`: a connected closed orientable surface) and every simplex of `J~` lies in a simplex with a vertex in `K~`. The link `S_w` contains `Lk(w)` as a full subcomplex. As `Lk(w)` is a graph, a simplex of `S_w` meets it in the empty set, a vertex or an edge. We did not need more on short cycles; what is needed for the metric is in 4.

## 3. Slit surfaces, pattern and quotient (Steps 3 and 4)

Let `Z` have 20 triangles at every vertex (from the tiling by triangles with the angles `pi/10`), and let the paths leave at least 5 triangles on either side at every inner vertex. The angles there are at least `5 pi/10 = pi/2`, so everything in Step 3 holds, with 5 in the place of 4.

Let `Ch~` be the set of chambers of Step 4 for `K~` and `J~`. The surfaces `Sigma_e, Sigma_w, Sigma_t` depend only on colors, so `G` acts on `Ch~`, by its action on flags, and this commutes with the involutions. The action is free, as `G` acts freely on the simplices of `K~`. There are finitely many orbits. Let `Ch = Ch~/G`, and `P = (X x Ch)/~` with the same rule as before. `P` is compact.

*Orbits do not change.* Let `T` be a set of types that contains at most two of the `e_i`. The map from `Ch~` to `Ch` is injective on each orbit of the group generated by the involutions in `T`. Reason: by the four cases of Step 5, which are about the pattern only, there is a vertex `w` of `K~` that belongs to the smallest simplex `tau` of the flag for all chambers of the orbit. (In Case 1 `tau` does not change; in the other cases `w` is named there; and every `T` lies in a set of the kind treated there.) If `c` and `gc` are in the same orbit, then `w` is the vertex of its color in `tau` and in `g tau`. So `gw = w` and `g = 1`.

So no involution has a fixed point on `Ch`, and the complexes `R_T(c)` for `Ch` are the same as for `Ch~`.

## 4. The links (Step 5)

Lemma 3 does not change. In the four cases let `y` have the color `k`. In each simplex of `R_T(c)` the edge between the vertices of the types `e_i` and `e_j` has the length `theta >= pi/p_k >= pi/5`; all other edges have the length `pi/2`.

- *Case 1.* The circle has length `20 theta >= 2 pi`.
- *Case 2.* The circle has length at least `10 theta >= 2 pi`.
- *Case 3.* The arcs have length at least `5 theta >= pi`, and the argument is the same.
- *Case 4.* `R_T(c) = L(S_w)`, where `w` has the color `k`. The edges of the 1-skeleton have length `theta` in `G_0 = Lk(w)`, and at least `10 theta >= 2 pi` outside `G_0`. Condition (1): a closed geodesic of `G_0` contains a cycle, so it has at least `2 p_k` edges and length at least `2 p_k * pi/p_k = 2 pi`. Condition (2): suppose that a geodesic path of length less than `pi` with ends in `G_Pi` leaves `G_Pi`. Then it contains a path without backtracking from a vertex `p` of `Pi` to a vertex `p'` of `Pi` that consists of whole edges which are not in `Pi`. They are edges of `G_0`, and there are fewer than `pi/theta <= p_k` of them. If `p = p'`, there is a cycle in `G_0` with fewer than `p_k` edges. If not, the edge `p p'` of `Pi` is in `G_0`, since `G_0` is full, and it is not in the path; so there is a closed walk with at most `p_k` edges that uses the edge `p p'` only once, and it contains a cycle. Both are impossible, as cycles have at least `2 p_k` edges.

So all spaces of directions are CAT(1). They are PL spheres for `n >= 4`. For `n = 3` they are 2-spheres or the surfaces `S_w`, as in the route `piecewise-hyperbolic-3-pseudomanifold-not-cubulable-pf`.

## 5. The rest (Steps 6, 7, 8)

*Step 6.* The triangles `D x (phi, D^1)` form in the space made from `Ch~` a copy of `K~`, by the argument given there. Dividing by `G`, we get in `P` one triangle for every triangle of `K`, one edge for every edge and one vertex for every vertex, so a copy of `K` with its metric. That it is locally convex is a statement on the spaces of directions, which are the same as before the division: at a vertex, a geodesic of length less than `pi` in `L(S_w)` between points of `G_0` lies in `G_0`, since edges outside `G_0` have length at least `2 pi`; at the other points nothing changes. So `pi_1(K)` is a quasiconvex subgroup of `pi_1(P)`. We replace `P` by the component that contains `K`.

*Steps 7 and 8* are for `n >= 4`. They use only that `P` is a finite complex `(X x Ch)/~` in which all links are PL spheres and CAT(1), and that no point of `X` lies on faces of all three types `e_i`. They do not change. This proves Theorem 1.

## 6. Theorem 2

Sandhu and Thom (arXiv:2610.24836, Sections 3 and 4) build a finite connected complex `K` of triangles with three vertices `O, V, W`, and give the triangles the metric of `D` with the angle `pi/2` at `O` and `pi/5` at `V` and `W`. Color `O, V, W` by `0, 1, 2`. Every triangle has the three vertices `O, V, W`. By the proof of their Lemma 4.1 the link at `O` is a graph without double edges and bipartite, so its cycles have at least 4 edges; the links at `V` and `W` have an immersion to a graph without double edges and with no cycle shorter than 10, so they have no double edges, and their cycles have at least 10 edges.

Every edge lies in a triangle. In their notation: for the edges `L_(x,u,j)` take `i` in `J(x)` with `alpha_x(i) = j` and `v = 0`; in the same way for `R_(x,v,k)`. For `A_(i,u,v)` one needs a point `x` with `i` in `J(x)`, that is, a point of the line `l_i` other than its mark, and a line has `q` points.

So Theorem 1 applies. The group of `K` is not sofic, by the proof of their Theorem A, which is about this complex, and subgroups of sofic groups are sofic. So `pi_1(P)` is not sofic. QED
