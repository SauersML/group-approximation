---
rg: 2
id: three-vertex-cat-minus-one-complex-fixed-points-pf
kind: route
title: The links are Cayley-type graphs of a group of order p^4 with girth 8, 6, 8 and small second eigenvalue, and averaging over neighbours contracts the energy
target: three-vertex-cat-minus-one-complex-fixed-points
requires: []
---

Notation of the claim. Write `(t, v)`; then `(0, v)(t, w) = (t, v + w)`, and conjugation of `(0, w)` by `(t, 0)` gives `(0, w(X + t))`. `U_2` is a subgroup:
`(X+t)^3 - X^3` plus `(X+t+s)^3 - (X+t)^3` is `(X+t+s)^3 - X^3`. The three subgroups have order `p` and meet pairwise in `1`.

## Step 1: the links

At the vertex `v_k` the triangle `g` has a corner between its sides `g U_i` and `g U_j`. So the link of `v_k` is the bipartite graph `L_ij` with
vertices the cosets of `U_i` and of `U_j`, `p^3` of each kind, and with one edge for each `g` in `F`, from `g U_i` to `g U_j`. It is `p`-regular, and it has no
double edges, because `U_i` and `U_j` meet in `1`. A closed path of length `2k` without backtracking gives a relation

    a_1 b_1 a_2 b_2 ... a_k b_k = 1,      a_1, ..., a_k in U_i - 1,   b_1, ..., b_k in U_j - 1.                      (1)

**`L_01` and `L_12` have no cycle of length less than 8.** Take `i` in `{0, 2}` and the other group `U_1`. Let `t_1, ..., t_k` be the first coordinates of
the `a`'s, `s_m = t_1 + ... + t_m`, and `b_m = (0, c_m X^2)`. All `t_m` and `c_m` are nonzero. (1) gives `s_k = 0`, and the second coordinate of
the product is `sum_m c_m (X + s_m)^2`; for `i = 2` there is the further term `(X + s_k)^3 - X^3 = 0`. Cyclically neighbouring `s_m` are different. For
`k = 1` this is impossible, since `t_1 = 0`. For `k = 2` and `k = 3` all `s_m` are different, and the squares of at most three different linear forms
`X + s_m` are linearly independent, because `p` is odd (Vandermonde). So all `c_m = 0`, a contradiction.

**`L_02` has no cycle of length less than 6.** Let `a_m = (t_m, 0)` and `b_m = (r_m, (X + r_m)^3 - X^3)`. Let `s_m` be the first coordinate of the product before
`b_m`, and `e_m = s_m + r_m` the one after `b_m`. Then `e_m` differs from `s_m` and from `s_(m+1)`, where `s_(k+1) = s_1`, as `e_k = 0`. The second
coordinate of the product is `sum_m ((X + e_m)^3 - (X + s_m)^3)`. As `p > 3`, it vanishes only if the `e_m` and the `s_m` have the same sum and the same sum of
squares. For `k = 1`, `e_1 = s_1`, a contradiction. For `k = 2` the pairs `{e_1, e_2}` and `{s_1, s_2}` are equal, but `e_1` differs from `s_1` and from `s_2`.

**Part 1.** `pi/4 + pi/3 + pi/4 < pi`, so the hyperbolic triangle exists. The links of `v_0`, `v_1`, `v_2` are `L_12`, `L_02`, `L_01`, and closed paths
without backtracking in them have length at least `8 pi/4`, `6 pi/3`, `8 pi/4`, which is `2 pi` each time. So `K_p` is locally CAT(-1). It is connected.
Its universal cover `X_p` is CAT(-1), so contractible, and `K_p` is aspherical; `Gamma_p` acts freely on a contractible complex of dimension 2,
so it is torsion-free. It acts on `X_p` cocompactly, so it is hyperbolic. Every edge has at least two triangles, so geodesics of `X_p` can be
extended, `X_p` is unbounded, and `Gamma_p` is infinite.

## Step 2: the eigenvalues

For a finite graph `L` with degrees `m(y)` let `lambda(L)` be the largest number with

    lambda(L) sum_y m(y) |h(y)|^2  <=  sum_(edges {y, y'}) |h(y) - h(y')|^2     whenever  sum_y m(y) h(y) = 0,                (2)

for real functions `h`, and then also for functions with values in a Euclidean space. For a `p`-regular bipartite graph with matrix `N` between the
two sides, `lambda(L) = 1 - sigma/p`, where `sigma` is the second singular value of `N`, counted with multiplicity, and `L` is connected if `sigma < p`.

The group `V` acts on `F` from the left, and simply transitively on the cosets of `U_0` and on those of `U_2`. Name these cosets `v U_0` and `v U_2`
with `v` in `V`. Let `psi` be a nontrivial additive character of the field; the characters of `V` are `psi(f(v))` for linear forms `f`.

**`L_01` and `L_12`.** Let `i` be `0` or `2`. The elements of the coset `v U_i` are `(t, v + u_t)` with `(t, u_t)` in `U_i`, and
`(t, v + u_t)(0, c X^2) = (t, v + c (X + t)^2 + u_t)` lies in the coset of `v + c (X + t)^2`. So `N N^*`, on functions on the cosets of `U_i`, is the convolution
on `V` with the sum of the point masses at `c (X + t)^2`, over all `c` and `t`. Its eigenvalue at the character of `f` is
`sum_t sum_c psi(c f((X + t)^2)) = p #{ t : f((X + t)^2) = 0 }`. If `f` is not zero, `f((X+t)^2) = f(X^2) + 2t f(X) + t^2 f(1)` is a nonzero polynomial in `t` of
degree at most 2, with at most 2 zeros. So `sigma <= (2p)^(1/2)`.

**`L_02`.** The cosets `v U_0` and `w U_2` are joined exactly if `v - w = (X + t)^3 - X^3` for some `t`. So `N` is a convolution, and its singular values are
`| sum_t psi(f((X + t)^3 - X^3)) |`. Here `f((X+t)^3 - X^3) = 3t f(X^2) + 3t^2 f(X) + t^3 f(1)`. If `f` is not zero this is a nonconstant polynomial in `t` of degree at most
`3 < p`. By Weil's bound the sum has absolute value at most `2 p^(1/2)`. So `sigma <= 2 p^(1/2)`.

If `p >= 17`, all links are connected and have `lambda >= 1 - 2/17^(1/2) > 0.51 > 1/2`.

## Step 3: averaging contracts the energy

Let `p >= 17`, `Gamma = Gamma_p`, `X = X_p`, `lambda = 0.51`, `kappa = 1/(2 lambda) < 1`. Let `Gamma` act by isometries on a Hadamard manifold `Y` with distance `d`.

`X` is a simplicial complex: the ends of an edge lie over different vertices of `K_p`; edges are geodesics of a CAT(-1) space, so two vertices span at most one
edge; and two triangles with the same vertices would give a double edge in a link. The link of a vertex `x` of `X` is a graph `L_x` as in Step 1, on the
neighbours `y` of `x`. For an edge `xy` let `m(xy) = p` be the number of triangles that contain it. This is the degree of `y` in `L_x`.

For equivariant maps `f, g` from the vertices of `X` to `Y` put

    D(f, g) = sum over Gamma-orbits of ordered pairs (x, y) of adjacent vertices of  m(xy) d(f(x), g(y))^2,        E(f) = D(f, f).

The sum is finite, `D(f, g) = D(g, f)`, and equivariant maps exist, because `Gamma` acts freely on the vertices, with three orbits. Given `f`, let `f'(x)` be the
barycentre of the points `f(y)`, `y` adjacent to `x`, with weights `m(xy)`: the unique point `b` where `sum_y m(xy) d(f(y), b)^2` is smallest. The map `f'` is equivariant.

**(a) `D(f, f') <= kappa E(f)`.** Fix `x` and put `b = f'(x)`. Let `h(y)` in the tangent space at `b` be the vector with `exp_b h(y) = f(y)`. As `b` is a minimum,
`sum_y m(xy) h(y) = 0`. We have `|h(y)| = d(f(y), b)`, and `|h(y) - h(y')| <= d(f(y), f(y'))`, because `Y` has nonpositive curvature. So (2) gives

    lambda sum_y m(xy) d(f(y), f'(x))^2  <=  sum over edges {y, y'} of L_x of  d(f(y), f(y'))^2.

Sum over the orbits of vertices `x`. The left side becomes `lambda D(f, f')`. On the right each triangle `x y y'` with a chosen vertex `x` occurs once, so each
edge `yy'` occurs `m(yy')` times, and the sum is `E(f)/2`.

**(b)** Let `g(x)` be the midpoint of `f(x)` and `f'(x)`. **Then `E(g) <= D(f, f')`.** For a midpoint `q` of `u` and `w` in `Y`, `d(q, z)^2 <= d(u, z)^2/2 + d(w, z)^2/2 - d(u, w)^2/4`.
Write `A, A'` for `f(x), f'(x)` and `B, B'` for `f(y), f'(y)`. Using the inequality for `g(y)`, and then twice for `g(x)`,

    d(g(x), g(y))^2 <= ( d(A,B)^2 + d(A',B)^2 + d(A,B')^2 + d(A',B')^2 - d(A,A')^2 - d(B,B')^2 ) / 4.

For four points of a CAT(0) space the squares of the diagonals of a quadrilateral have a sum at most that of the squares of the four sides. For the
quadrilateral `A', A, B', B` this says `d(A',B')^2 + d(A,B)^2 <= d(A',A)^2 + d(A,B')^2 + d(B',B)^2 + d(B,A')^2`. So

    d(g(x), g(y))^2 <= ( d(A',B)^2 + d(A,B')^2 ) / 2,

and the weighted sum over the orbits of pairs is `E(g) <= D(f, f')`.

**(c) The fixed point.** By (a) and (b), `E(g) <= kappa E(f)`. Also, for every `x`, with sums over the neighbours `y` of `x`,

    d(f(x), g(x))^2 = d(f(x), f'(x))^2 / 4 <= sum_y m(xy) ( d(f(x), f(y))^2 + d(f(y), f'(x))^2 ) / 2  <=  E(f),

as the sum of the weights is at least 1. Start with any `f_0` and put `f_(n+1) = g` for `f = f_n`. Then `E(f_n) <= kappa^n E(f_0)`, and `d(f_n(x), f_(n+1)(x)) <= (kappa^n E(f_0))^(1/2)` is
summable. So `f_n` converges at each vertex to an equivariant map `f_*` with `E(f_*) = 0`. It is constant on adjacent vertices, so constant, as `X` is connected. Its
value is a point of `Y` fixed by `Gamma`. This proves part 2.

**Part 3.** Let `N` be a complete Riemannian manifold of nonpositive curvature. By the theorem of Cartan and Hadamard its universal cover is a Hadamard manifold, on
which `pi_1(N)` acts freely by isometries. A homomorphism from `Gamma` to `pi_1(N)` gives an action of `Gamma` with a fixed point. So its image is trivial. As
`Gamma` is not trivial, it is not a subgroup of `pi_1(N)`. QED

**Remarks.** Step 3 uses only that `X` is a connected simplicial complex of dimension 2 with a free cocompact action and connected links with `lambda > 1/2`. A small
program computed the girths, 8, 8 and 6, and the second singular values for `p = 5, 7, 11`, and the sums of Step 2 for `p <= 19`; they agree with the bounds. The proof does not use it.
