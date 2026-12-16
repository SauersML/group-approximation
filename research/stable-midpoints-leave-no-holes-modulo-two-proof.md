---
rg: 2
id: stable-midpoints-leave-no-holes-modulo-two-proof
kind: route
title: The class of a large sphere is the sum of the classes that belong to the single arguments of the middle, and these are equal by symmetry
target: stable-midpoints-leave-no-holes-modulo-two
requires:
  - groups-in-which-every-finite-set-has-a-centre
---
**The complexes.** For a metric space `X` and `s >= 0` let `R_s(X)` be the simplicial set whose `m`-simplices are all sequences `(x_0,...,x_m)` of points of `X` with mutual distances at most `s`; faces omit a point, degeneracies repeat a point. For a field `F` let `H_i(R_s(X))` be its homology with coefficients in `F`. It is the homology of the Rips complex of `X`, the simplicial complex whose simplices are the finite nonempty sets of diameter at most `s`. For `s <= t` we have `R_s(X) -> R_t(X)`. If `X^k` has the maximum metric, then `R_s(X^k) = R_s(X)^k`, the product of simplicial sets.

(1) A map `u: X -> Y` with `d(u(x),u(y)) <= K d(x,y) + K` gives a map `R_s(X) -> R_(Ks+K)(Y)`.

(2) If `u, v: X -> Y` are two such maps with `d(u(x),v(x)) <= K` for all `x`, then they give the same map `H_i(R_s(X)) -> H_i(R_(Ks+2K)(Y))`. The usual homotopy uses the simplices `(u(x_0),...,u(x_i),v(x_i),...,v(x_m))`, and `d(u(x),v(y)) <= K + Ks + K`.

(3) (Brown's criterion.) `G` is of type `FP_infinity` over `F` if for every `i >= 1` and every `s >= 1` there is a `t >= s` such that `H_i(R_s(G)) -> H_i(R_t(G))` is zero. Here `G` acts on the Rips complexes with finite stabilizers and finitely many orbits of simplices in each dimension, and their union is contractible. (Finite groups are of type `FP_infinity` over every field, so finite stabilizers do no harm.) For `s >= 1` they are connected.

**Part 1.** Let `F` be the field with `p` elements, `p` a divisor of `k`, and `c` a stable middle for `k` points. We show the condition in (3) by induction on `i`. Let `i >= 1`, and suppose that it holds for all degrees `j` with `1 <= j < i`. Let `s >= 1`, and `t >= s` such that `H_j(R_s(G)) -> H_j(R_t(G))` is zero for `1 <= j < i`. We show that `H_i(R_s(G)) -> H_i(R_(Kt+2K)(G))` is zero.

Let `z` be in `H_i(R_s(G))`, and `D: R_s(G) -> R_s(G)^k` the diagonal. By the Kuenneth formula over the field `F`

`H_i(R_s(G)^k) = sum of H_(i_1)(R_s(G)) (x) ... (x) H_(i_k)(R_s(G))` over `i_1 + ... + i_k = i`,

and `H_0 = F`. The part of `D(z)` in the summand with `i_l = i` and all other degrees 0 is `z` at the place `l`, since the composition of `D` with the projection to the factor `l` is the identity. In all other summands at least two degrees are positive, so all are smaller than `i`. So these parts become zero in `H_i(R_t(G)^k)`. For `l = 1,...,k` let `e_l: G -> G^k` be the map `x -> (1,...,x,...,1)` with `x` at the place `l`. So in `H_i(R_t(G)^k)`

`D(z) = e_1(z) + ... + e_k(z)`.

Now apply `c`. By (1) and (2), in `H_i(R_(Kt+2K)(G))`: `c D(z) = z`, since `d(c(x,...,x),x) <= K`; and `c e_1(z) = ... = c e_k(z)`, since `c(e_l(x))` and `c(e_1(x))` arise from each other by a permutation of the arguments. So `z = k c e_1(z) = 0`, as `p` divides `k`. (We may assume that `K >= 1`; the identity map also satisfies the inequality in (1).)

**Part 2.** Let `F` be any field and `n >= 2`. Let `T` be the Cayley tree of the free group of rank 2 with respect to the standard generators, and `h: T -> R` the function that is the exponent sum on the vertices and linear on the edges. At each vertex two edges go up and two go down. The group `F_2^n` acts on `T^n`, and `S_n` preserves the function `h(y) = h(y_1) + ... + h(y_n)`. Let `Y` be the set of all `y` in `T^n` with `h(y) = 0`. It is a complex of dimension `n-1`: its cells are the intersections with the products of edges and vertices of `T`. `S_n` acts freely on `Y`, with finitely many orbits of cells.

*`Y` has no homology in degrees `1,...,n-2`, and is connected.* By the theorem of Bestvina and Brady `T^n` arises from `Y`, up to homotopy, by attaching cones over copies of the ascending and descending links. These are joins of `n` copies of two points, so they are spheres of dimension `n-1`. As `T^n` is contractible, `Y` is `(n-2)`-connected.

(4) *If `S_n` is of type `FP_n` over `F`, then `H_(n-1)(Y;F)` is a finitely generated `F[S_n]`-module.* The cellular chain groups `C_0, ..., C_(n-1)` of `Y` are finitely generated free `F[S_n]`-modules, and `0 -> H_(n-1)(Y;F) -> C_(n-1) -> ... -> C_0 -> F -> 0` is exact. Now use the standard lemma on partial resolutions (Bieri; Brown, *Cohomology of groups*, VIII.4.3).

*A test for cycles.* Let `N >= 1`. Let `q_i` be a vertex of the tree number `i` with `h(q_i) = N`, and `u_i`, `v_i` its two edges that go down. Let `B_i` be the component of `T - {q_i}` that contains the inner points of `u_i`. The heights `(h(y_1),...,h(y_n))` map each cell of `Y` injectively to the plane `E = {w in R^n: w_1 + ... + w_n = 0}`. We orient the cells of dimension `n-1` by an orientation of `E`. Let `w` be a point of `E` close to 0 which is not in the image of a cell of dimension less than `n-1`. For a cycle `z` of dimension `n-1` in `Y`, with coefficients in `F`, let `phi(z)` be the sum of the coefficients in `z` of those cells of dimension `n-1` whose image contains `w` and whose inner points `y` satisfy `y_i in B_i` for all `i`. This is a linear function of `z`.

(5) *If the support of `z` has diameter less than `N`, then `phi(z) = 0`.* Here we use the metric on `T^n` that is the maximum of the metrics of the trees. Suppose that for every `i` the support contains a point `y^i` whose coordinate number `i` is `q_i`. The function `h` on a tree changes by at most the distance. So all coordinates of `y^1` have height greater than `N - N = 0`, which contradicts that their sum is 0. So there is an `i`, say `i = 1`, such that no point of the support has first coordinate `q_1`. The part of the support with first coordinate in `B_1` is open and closed in the support. So it carries a cycle `z'`, and `phi(z) = phi(z')`. The part `z''` of `z'` in which also `y_i` is in `B_i` for `i = 2,...,n` is a chain whose boundary lies in the set of points where `y_i = q_i` for some `i >= 2`. So the image of this boundary in `E` lies in the union of the sets `w_i = N`, `i = 2,...,n`. The number of times the image of `z''` covers a point of `E` is constant, with values in `F`, on the connected set of all `w` in `E` with `w_i < N` for `i = 2,...,n`, outside of the images of small cells. This set is not bounded, as `w_1` can be large, and `z''` has bounded image. So this number is 0. For the point `w` near 0 it is `phi(z)`.

(6) *There is a cycle `z` with `phi(z)` equal to 1 or -1.* Let `U_i` and `V_i` be two rays in the tree number `i` that start at `q_i` with the edges `u_i` and `v_i` and go down for ever. Let `Delta` be the simplex of all `w` in `E` with `w_i <= N` for all `i`. For each subset `S` of `{1,...,n}` let `Delta_S` be the set of all `y` in `Y` with `y_i` in `V_i` for `i` in `S` and in `U_i` for `i` not in `S`. The heights map `Delta_S` homeomorphically to `Delta`. Let `z` be the sum of the chains `(-1)^|S| Delta_S`. The wall `w_i = N` of `Delta_S` is also a wall of the `Delta_(S')`, where `S'` arises from `S` by adding or removing `i`, since `y_i = q_i` there. These two have opposite signs. So `z` is a cycle; it is an octahedron for `n = 3`. Only the cells of `Delta_S` with `S` empty have `y_i` in `B_i` for all `i`, and one of them has `w` in its image. So `phi(z) = +-1`.

Suppose that `S_n` is of type `FP_n` over `F`. By (4) there are finitely many cycles whose translates under `S_n` generate `H_(n-1)(Y;F)`, which is the space of all cycles of dimension `n-1`, as `Y` has dimension `n-1`. `S_n` acts by isometries. Choose `N` larger than the diameters of the supports of these cycles. Then `phi` is 0 on all their translates by (5), so on all cycles. This contradicts (6).

If `S_n` had a stable middle for `k` points, `k >= 2`, it would be of type `FP_infinity` over the field with `p` elements, for a prime divisor `p` of `k`, by part 1.

**Part 3.** The Dehn functions are in the cited papers. The presentation of `S_3` with the 5 generators `a, b, c, d, s` is given there. The group `F_2 x F_2 x F_2` acts properly and cocompactly on a product of three trees, a CAT(0) cube complex; so its finite sets have centres with one common constant (`groups-in-which-every-finite-set-has-a-centre`, part 5). QED
