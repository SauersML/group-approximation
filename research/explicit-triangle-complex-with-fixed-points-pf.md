---
rg: 2
id: explicit-triangle-complex-with-fixed-points-pf
kind: route
title: The link is the incidence graph of points and of some lines in affine 3-space; three directions are always independent, and the eigenvalues count the zeros of one quadratic polynomial
target: explicit-triangle-complex-with-fixed-points
requires:
  - three-vertex-cat-minus-one-complex-fixed-points
---

## The group

Let `V` be the space of polynomials in `X` of degree at most 2 over the field with `p` elements, and `F` the group of pairs `(t, v)`, `t` in `Z/p`, `v` in `V`, with

    (t, v)(s, w) = (t + s, v(X) + w(X + t)).

The coefficient of `X^2` in the second coordinate of the product is the sum of the two coefficients. So `(t, v) -> (coefficient of X^2 in v) - t` is a homomorphism from `F` onto `Z/p`. Its kernel consists of the elements `(t, tX^2 + bX + c)`. Write this element as `(t, b, c)`. Since `s(X + t)^2 + d(X + t) + e = sX^2 + (2ts + d)X + (st^2 + dt + e)`, the product is the one of the claim. So `Q` is a group of order `p^3`. In this notation

    s_t = (t, t(X + t)^2) = (t, 0)(0, tX^2).                                                   (1)

## Part 1

If `a` and `b` are given, `abc` lies in `S` for exactly `p` elements `c`; the same holds for the other two pairs. So each edge lies in `p` triangles. Let `L` be the bipartite graph on two copies of `Q` in which `u` and `v` are joined if and only if `uv` lies in `S`. Every vertex link is isomorphic to `L`: for the link of `a` put `u = ab`, `v = c`; for the link of `b` put `u = ab`, `v = c`; for the link of `c` put `u = a`, `v = bc`. The graph `L` is `p`-regular and has no double edges by definition.

*Points and lines.* Let `u` be a vertex of the first kind. Name it by the second coordinate of `u^-1`, a point of `V`. This is a bijection from `Q` to `V`, since the first coordinate of an element of `Q` is the coefficient of `X^2` in the second one. Name a vertex `v = (a, z)` of the second kind by the affine line

    { z + c (X + a)^2 : c in Z/p }                                                                 (2)

in `V`. The direction `(X + a)^2` determines `a`, and every line with this direction contains exactly one point `z` whose coefficient of `X^2` is `a`. So the vertices of the second kind are named by the lines with a direction of the form `(X + a)^2`, each one once. By (1), `s_x^-1 = (0, -xX^2)(-x, 0) = (-x, -xX^2)`. The neighbours of `v` are the `u` with `uv = s_x`, for `x` in `Z/p`, and

    u^-1 = v s_x^-1 = (a, z)(-x, -xX^2) = (a - x, z - x(X + a)^2).

So the names of the neighbours of `v` are exactly the points of the line (2). Hence `L` is the incidence graph of the points of `V` and these lines.

*Short cycles.* A cycle with 4 edges would be two different lines with two common points. A cycle with 6 edges would be three different points and three different lines, each of which contains two of the points: a triangle. Any two of its sides have different directions, because different parallel lines do not meet. The three sides, as vectors, are multiples of `(X + a)^2`, `(X + b)^2`, `(X + c)^2`, not 0, with `a, b, c` different, and their sum is 0. But these three polynomials are linearly independent: as `p` is odd, this is the determinant of Vandermonde. So there is no such cycle.

## Part 2

Let `N` be the matrix whose rows are the points `w` of `V` and whose columns are the lines, with entry 1 if the point lies on the line, and 0 otherwise. Let `sigma` be the second singular value of `N`, counted with multiplicity; the first one is `p`. The first eigenvalue of `L` is `1 - sigma/p`.

The entry of `N N^T` at `(w, w')` is the number of lines that contain both points. This is the number of pairs `(a, c)` with `w' - w = c (X + a)^2`, also for `w = w'`. So `N N^T` is a convolution on the abelian group `V`. Its eigenvectors are the characters `w -> psi(f(w))`, where `psi` is a fixed nontrivial character of `Z/p` and `f` runs over the linear maps from `V` to the field. The eigenvalue is

    sum_a sum_c psi(c f((X + a)^2)) = p . (number of a with f((X + a)^2) = 0).

For `f = 0` this is `p^2`. For `f != 0`, `f((X + a)^2) = f(X^2) + 2a f(X) + a^2 f(1)` is a polynomial in `a` of degree at most 2, not the zero polynomial, because `p` is odd and `1, X, X^2` span `V`. So it has at most two zeros, and the eigenvalue is at most `2p`. Hence `sigma <= (2p)^(1/2)`, and the first eigenvalue is at least `1 - (2/p)^(1/2)`.

## Part 3

Hyperbolic triangles with three angles `pi/4` exist, as `3 pi/4 < pi`. Every closed geodesic in a link has at least 8 edges of length `pi/4`, so its length is at least `2 pi`. So `K` is locally CAT(-1). It is finite and connected, so `pi_1(K)` acts freely and cocompactly on a CAT(-1) space. Hence it is word-hyperbolic and torsion-free.

Let `p >= 11`. Then `(2/p)^(1/2) < 0.43`, so `sigma < p`, the links are connected, and their first eigenvalue is above `0.57 > 1/2`. Step 3 of `three-vertex-cat-minus-one-complex-fixed-points-pf` applies to `pi_1(K)` and the universal cover of `K`, with any `lambda` between `1/2` and `0.57`; it uses only that the universal cover is a connected simplicial complex of dimension 2 with a free cocompact action and connected links with first eigenvalue above `1/2`. (It is a simplicial complex, since it is a covering of one.) So every action of `pi_1(K)` by isometries on a Hadamard manifold has a fixed point.

The universal cover is unbounded, since every edge lies in at least two triangles and so geodesics can be extended. So `pi_1(K)` is not trivial. The fundamental group of a complete Riemannian manifold of nonpositive curvature acts freely by isometries on a Hadamard manifold. So it does not contain `pi_1(K)`. []

**A test** (not used). A small program checked the group law, that there are no cycles with 4 or 6 edges, and that the largest eigenvalue of `N N^T` on functions with sum 0 is `2p`, for `p = 5, 7, 11`.
