---
rg: 2
id: hyperbolic-cubed-4-manifolds-have-positive-euler-proof
kind: route
title: "Two crossing hyperplanes meet in a surface of genus at least two; in a finite cover their union carries L2-homology in degree two, and nothing can cancel it, because the boundary of a neighbourhood consists of aspherical 3-manifolds"
target: hyperbolic-cubed-4-manifolds-have-positive-euler
requires: []
---

**Theorem 1.** *Let `Y` be a closed 4-manifold with the structure of a nonpositively curved cube complex. If `D = pi_1(Y)` is word-hyperbolic, then `chi(Y) > 0`.*

**Theorem 2.** *Let `W` be a word-hyperbolic Coxeter group whose nerve is a triangulated closed 3-manifold with the homology of the 3-sphere. Then the rational Euler characteristic of `W` is positive.*

**Corollary.** *If `Y` is a closed 4-manifold with a nonpositively curved cube structure and `chi(Y) = 0`, then the universal cover of `Y` contains a flat plane.* (By the flat plane theorem a group that acts properly and cocompactly on a CAT(0) space without flat planes is hyperbolic.)

Betti numbers `b_i(G)` are L2-Betti numbers of groups. All groups to which we apply them below are torsion-free. We write `U(G)` for the algebra of operators affiliated with the von Neumann algebra of `G`; it is a von Neumann regular ring, `b_i(G) = dim H_i(G; U(G))`, and for a subgroup `H` of `G` the ring `U(G)` is flat over `U(H)` and the dimension of `H_i(H; U(G))` is `b_i(H)` (Lueck; Reich).

## 0. The walls

Let `X` be the universal cover of `Y`, a CAT(0) cube complex, and let `D` act on it. It is a CAT(0) space and it is `delta`-hyperbolic; we take one `delta` that serves for thin triangles and for the inequality of Gromov products. A *wall* is a hyperplane of `X`. We use the following facts.

- Links of vertices of `X` are homology 3-spheres that are flag complexes. So a wall `w` is a CAT(0) cube complex and a 3-manifold (links in a homology 3-manifold are 2-spheres), it is convex in `X`, it separates `X` into two convex halves, and `Stab_D(w)` acts on it cocompactly.
- Two different walls that meet cross in a convex subset `w n w'`, which is a CAT(0) square complex and a surface, so a plane. The stabilizer of `w n w'` acts on it cocompactly. A neighbourhood of `w n w'` in `X` is the product of `w n w'` with a square, in which `w` and `w'` are the two middle lines. So `w` and `w'` are orthogonal along `w n w'`.
- Every square of `X` gives two walls that cross.

*The crossing graph.* Its vertices are the walls, its edges the pairs of walls that cross. **It is connected:** the walls through the edges at one vertex `v` of `X` are the vertices of the link of `v`, and two of them cross if they are joined in the link, which is connected. Walls of neighbouring vertices of `X` are linked because the edge between the vertices belongs to both.

*Finite index.* `chi(Y)` is multiplicative under finite covers, so we may replace `D` by subgroups of finite index. By Agol's theorem `D` is virtually special, and by Haglund and Wise every quasiconvex subgroup of `D` is then an intersection of subgroups of finite index (is *separable*). So we may assume: `Y` is orientable; walls in one `D`-orbit do not cross each other; stabilizers of walls do not exchange the two sides (hyperplanes of special cube complexes are embedded and, after a further finite cover if necessary, two-sided).

## 1. A surface of genus at least two

Fix two walls `x`, `y` that cross, and let `F = x n y`. Let `S = Stab(x)`, `T = Stab(y)`, `C = S n T`. Exactly two walls pass through the middle of a square, so an element of `D` that preserves `F` preserves `x` and `y` or exchanges them; the second is excluded. So `C = Stab(F)` acts cocompactly and freely on the plane `F`. It is the group of a closed surface, orientable because all sides are preserved. `D` is hyperbolic and torsion-free, so it does not contain `Z^2`. The surface is not a sphere. Hence `chi(C) < 0`.

`S` and `T` are the groups of the closed aspherical 3-manifolds `x/S`, `y/T`. They are hyperbolic, as quasiconvex subgroups.

## 2. Broken geodesics

**(2.1)** *There is `c`, which depends only on `delta`, such that in every geodesic triangle in `X` with angle at least `pi/2` at the corner `p` and other corners `a, b` the Gromov product `(a|b)_p` is at most `c`.* Let `r = (a|b)_p`, and take the points at distance `r` from `p` on the two sides. By hyperbolicity their distance is at most `4 delta`. By the CAT(0) inequality it is at least `2 r sin(pi/4)`. QED

**(2.2)** *Let `R > 4(c + delta)`. Let `w_0, w_1, ..., w_n` be walls, `n >= 2`, such that `w_(i-1)` and `w_i` cross in `F_i`, and the distance of `F_i` and `F_(i+1)` is at least `R` for `1 <= i < n`. Then `w_0` and `w_n` are different and disjoint. More precisely, for `p in w_0` and `q in w_n` there are points `x_i in F_i` such that the path `p, x_1, ..., x_n, q`, with a geodesic of `w_0, w_1, ..., w_n` in each step, has length at most `K d(p, q) + K`, where `K` depends only on `c`, `delta` and `R`.*

*Proof.* Let `x_0 = p`, let `x_i` be the point of `F_i` nearest to `x_(i-1)`, and `x_(n+1) = q`. Then `x_(i-1)` and `x_i` lie in `w_(i-1)`, and `x_i`, `x_(i+1)` lie in `w_i`. The geodesic from `x_i` to `x_(i-1)` runs in `w_(i-1)` and starts orthogonally to `F_i`. By the product structure near `F_i` it starts orthogonally to `w_i`. So the angle at `x_i` is at least `pi/2` (or one of the two pieces is a point), and `(x_(i-1)|x_(i+1))_(x_i) <= c` for `1 <= i <= n`. We claim `(p|x_(i+1))_(x_i) <= c + delta` for `1 <= i <= n`. For `i = 1` this is clear. For `i >= 2`

    c >= (x_(i-1)|x_(i+1))_(x_i) >= min( (x_(i-1)|p)_(x_i), (p|x_(i+1))_(x_i) ) - delta,

and `(x_(i-1)|p)_(x_i) = d(x_i, x_(i-1)) - (p|x_i)_(x_(i-1)) >= R - (c + delta) > c + delta`. So the minimum is the second term, which proves the claim. Hence `d(p, x_(i+1)) >= d(p, x_i) + d(x_i, x_(i+1)) - 2(c + delta)`. The sum over `i` gives

    d(p, q) >= sum_(i=0..n) d(x_i, x_(i+1)) - 2n(c + delta).

The `n - 1` inner pieces have length at least `R`, and `2n <= 4(n - 1)`. So `d(p, q) >= (n - 1)(R - 4(c + delta)) > 0`, and the statement on lengths follows as well. This holds for all `p in w_0`, `q in w_n`, so these walls are disjoint. QED

## 3. Two walls and their tree

**(3.1) Choice of `S'` and `T'`.** `C` acts cocompactly on `F`. So there are only finitely many double cosets `C s C` in `S`, `s` not in `C`, such that the distance of `F` and `sF` is less than `R`; and the same for `T`. `C` is quasiconvex, so separable. Let `D_1` be a subgroup of finite index in `D` that contains `C` and none of the finitely many representatives. Since `D_1` contains `C`, it is disjoint from these double cosets. Let `S' = S n D_1`, `T' = T n D_1`. Then `S' n T' = C`, and `d(F, sF) >= R` for all `s` in `S' - C` and all `s` in `T' - C`.

**(3.2)** *Let `P` be the subgroup generated by `S'` and `T'`. Then `P` is the amalgamated product `S' *_C T'`. Two different walls among the translates `gx`, `gy`, `g in P`, cross exactly if they are neighbours in the Bass-Serre tree of this product, and otherwise they are disjoint. The stabilizers of `x` and `y` in `P` are `S'` and `T'`. `P` is quasiconvex in `D`.*

*Proof.* Let `A = S' *_C T'`, with its tree and the natural map `f : A -> D`. Send the vertex `aS'` to the wall `f(a)x` and `aT'` to `f(a)y`. Neighbours go to walls that cross in a translate of `F`. Let `v_0, ..., v_n` be a path in the tree without backtracking, `n >= 2`, and let `F_i` be the translates of `F` that belong to its edges. Two successive edges at `v_i` differ by an element of a conjugate of `S' - C` or `T' - C`. So `d(F_i, F_(i+1)) >= R`, and by (2.2) the walls of `v_0` and `v_n` are disjoint. Walls of neighbours are different too, since they cross. So the map from vertices to walls is injective, with the crossings as stated. Let `a` be in the kernel of `f`. Then `a` fixes all vertices of the tree, so it lies in `S'`, on which `f` is injective. So `a = 1`. The stabilizers are as in the tree. Let `Z` be the union of the walls `gx`, `gy`, `g in P`. It is connected, `P` acts on it cocompactly, and by (2.2) two points of `Z` can be joined in `Z` by a path of length at most `K d(p, q) + K` (for points in one wall or in two neighbouring walls this is clear, by the angle `pi/2`). So an orbit of `P` is quasi-isometrically embedded in `X`. QED

`Z` is a tree of convex sets `w` glued along convex sets, so `Z` is contractible, and `Z/P` is the union of the closed 3-manifolds `x/S'` and `y/T'`, which meet in the closed surface `F/C`.

**(3.3)** *There is a subgroup `D'` of finite index in `D` that contains `P` and such that `gZ n Z` is empty for all `g in D' - P`.* Let `K_0` be a compact set with `P K_0 = Z`. Only finitely many `g in D` satisfy `g K_0 n K_0 != empty`. As `P` is separable, there is `D'` of finite index that contains `P` and none of these `g` outside `P`. If `gz = z'` with `g in D'`, `z, z' in Z`, write `z = pk`, `z' = p'k'`. Then `p'^-1 g p` moves `k` to `k'`, so it is in `P`, and `g in P`. QED

## 4. The boundary of a neighbourhood

Let `N` be a small closed `D'`-invariant regular neighbourhood of the union of all `gZ`, `g in D'`: take the points at distance at most `r` from a wall in this union. The boundary has corners, which do no harm. By cocompactness the distances between different `gZ`, and between different planes `F_i` in one wall, are bounded below; let `r` be less than half of these bounds. Then the components of `N` are neighbourhoods `N(gZ)` of the different `gZ`. Let `B` be a component of the boundary of `N(Z)`.

**(4.1)** *`B` is contractible, and its stabilizer in `D'` is the group of a closed aspherical orientable 3-manifold.*

*Proof.* `B` consists of pieces. A piece is a parallel copy of a set `A`, where `A` is the closure of a component of `w - (F_1 u F_2 u ...)`; here `w` is a wall in `Z` and the `F_i` are the planes in which `w` crosses other walls of `Z`. By (3.2) these planes are disjoint, and each separates `w` into two convex halves, so `A` is convex. Along the copy of a plane `F_i` in the boundary of `A` the set `B` turns and goes on along a copy of a piece `A'` of the other wall through `F_i`, on the side given by the corner. So `B` is a graph of contractible sets glued along contractible sets. The graph has the pieces as vertices and the corner planes as edges. Map it to the tree of (3.2): the piece of `w` goes to the vertex `w`, the corner plane at `F_i` to the edge `F_i`. The edges at a piece `A` are the different planes `F_i` in the boundary of `A`, so they go to different edges. So the map is locally injective, and a connected graph with a locally injective map to a tree is a tree. Hence `B` is contractible. `N(Z)/P` is compact, so its boundary is a closed 3-manifold; its components are the quotients `B/Stab(B)`, and they are orientable, since `Y` is orientable and the boundary is two-sided. QED

`X` is simply connected, so every component of the boundary of `N` separates `X`. The dual graph of this family is a tree `Q` on which `D'` acts without inversions: one vertex for each component of `N` and of the complement of `N`, one edge for each boundary component. By (3.3) the stabilizer of the vertex `N(Z)` is `P`. The edge stabilizers are conjugates of finitely many groups of closed aspherical orientable 3-manifolds.

## 5. L2-homology

**(5.1)** *Closed aspherical orientable 3-manifolds have `b_i = 0` for all `i`* (Lott and Lueck, Invent. Math. 120 (1995), together with geometrization). So this holds for `S`, `T`, `S'`, `T'`, for all stabilizers of walls, and for the edge stabilizers of `Q`. For the surface group `C` we have `b_1(C) = -chi(C) > 0` and `b_0(C) = b_2(C) = 0`.

**(5.2)** *`b_2(P) = -chi(C) > 0`.* Mayer-Vietoris for `P = S' *_C T'` with coefficients `U(P)`:

    0 = H_2(S') + H_2(T')  ->  H_2(P)  ->  H_1(C)  ->  H_1(S') + H_1(T') = 0     (up to dimension 0).

**(5.3)** *`b_2(D') >= b_2(P)`.* The action on the tree `Q` gives an exact sequence with coefficients `U(D')`

    (sum over edges) H_2(edge group)  ->  (sum over vertices) H_2(vertex group)  ->  H_2(D'),

and the left term has dimension 0. One of the vertex groups is `P`. QED

**(5.4)** *`b_1(D) = 0`.* Let `b : D -> U(D)` be a 1-cocycle. For a wall `h` let `D_h` be its stabilizer. It is the group of a closed aspherical 3-manifold, so `H^1(D_h; U(D))` has dimension `b_1(D_h) = 0` (a finite free complex over a regular ring splits, so its homology and the cohomology of the dual complex have the same dimensions). It is a finitely presented module over the regular ring `U(D)`, so it is projective, and a finitely generated projective module of dimension 0 is 0. So there is `xi_h` in `U(D)` with `b(g) = g xi_h - xi_h` for `g in D_h`. As `D_h` is infinite, no nonzero element of `U(D)` is fixed by it, and `xi_h` is unique. If `h` and `k` cross, then `D_h n D_k` is a surface group, so it is infinite, and `xi_h - xi_k` is fixed by it. So `xi_h = xi_k`. The crossing graph is connected, so all `xi_h` are one element `xi`. For `g in D` the cocycle identity shows `xi_(gh) = g xi_h - b(g)`. So `b(g) = g xi - xi` for all `g`. Hence `H^1(D; U(D)) = 0` and `b_1(D) = 0`. QED

**End of the proof of Theorem 1.** `Y` is a closed aspherical orientable 4-manifold with infinite group. So `b_0(D) = b_4(D) = 0`, `b_3(D) = b_1(D) = 0` by duality, and `chi(Y) = b_2(D) = b_2(D') / [D : D'] > 0`. QED

## 6. Coxeter groups

Let `W` be as in Theorem 2, and let `X` be its Davis complex with Moussong's CAT(0) metric. It is a contractible homology 4-manifold on which `W` acts properly and cocompactly. Walls are the fixed sets of reflections. Changes in the proof:

- Near an inner point of a face of a chamber, `X` is the product of a Euclidean space, on which a finite reflection group acts, with a cone. So walls are homology 3-manifolds, hence 3-manifolds, and two walls that cross do so in a surface, a contractible one. The angle between two crossing walls is one of finitely many positive numbers. So (2.1) holds with the smallest of these angles in place of `pi/2`. In (2.2) the geodesic from `x_i` to `x_(i-1)` starts orthogonally to `F_i` in `w_(i-1)`, so its angle with `w_i` is at least the smallest angle between walls.
- Two walls `x, y` of a chamber cross if the product of the two reflections has finite order. The nerve is connected, so the crossing graph is connected.
- Hyperbolic Coxeter groups are virtually special (Haglund and Wise, *Coxeter groups are virtually special*, with Niblo and Reeves for cocompactness). Let `D` be a torsion-free subgroup of finite index that preserves orientation. More than two walls may pass through `F`, and an element of `S` may preserve `F` and move `y`, or exchange sides. Let `S_0` and `T_0` be the subgroups of `S` and `T` that preserve the sides of `x` and of `y`; they have index at most 2. Let `C = S_0 n T_0`. It has finite index in the stabilizer of `F`. `S_0`, `T_0` and `C` are quasiconvex, so separable. From (3.1) on, work with `S_0` and `T_0` in place of `S` and `T`: there are again only finitely many double cosets `C s C` with `s` in `S_0 - C` or `T_0 - C` and `d(F, sF) < R`, among them those of the elements that preserve `F`. So one can choose `D_1` as before, and put `S' = S_0 n D_1`, `T' = T_0 n D_1`. The rest of Section 3 shows that the stabilizers of `x` and `y` in `P`, and by (3.3) in `D'`, are `S'` and `T'`, so they preserve sides.
- In (5.1) and (5.4) a stabilizer `D_h` may exchange the sides of `h`, so that `h/D_h` is not orientable. Then a subgroup of index 2 is the group of an orientable closed aspherical 3-manifold. As L2-Betti numbers are multiplicative, `b_i(D_h) = 0` still holds.
- The boundary pieces in Section 4 are as before: only the walls in `Z` matter, and exactly two of them pass through each translate of `F`. The four sectors between them are no longer right-angled, but each has an angle less than `pi`, so in each sector two pieces of the boundary meet in one copy of `F`.

So `b_2(D) > 0`, `b_1(D) = 0`, and `chi(W) = chi(D)/[W : D] > 0`.

## What is used

Agol (virtually special), Haglund and Wise (separability; Coxeter groups), Lott and Lueck with geometrization (3-manifolds), standard facts on L2-Betti numbers. Davis and Okun's inequality `chi >= 0` is not used.

**The right-angled case of Theorem 2 is easier** (remark of the reader). For a right-angled `W` with nerve `L` one has `16 chi(W) = f_1 - 5 f_0 + 16`. If `W` is hyperbolic, `L` has no induced 4-cycle. So any edge of `L` can be contracted, the result is again a flag complex, and `16 chi` drops by `k - 4 >= 1`, where `k >= 5` is the length of the link of the edge. By Davis and Okun (arXiv:math/0102104) the new value is still at least 0. So `chi(W) >= 1/16`.

## What is not claimed

Nothing is said about hyperbolic Poincare duality groups of dimension 4 that have no two crossing walls of this kind, for example groups that act on a cube complex which is not a 4-manifold.
