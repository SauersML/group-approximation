---
rg: 2
id: commuting-directions-force-long-detours-proof
kind: route
title: The middle part of the tree path from x to z^m x is an almost invariant finite set for every group that commutes with z and has short detours
target: commuting-directions-force-long-detours
requires:
  - broken-2-cells-at-least-second-l2-betti-number
  - detours-to-a-tree-have-logarithmic-length
---

Words are read from right to left, `F = F(S)`, `q : F -> G`.

## 0. The presentation

Let `U` be a finite set of generators of `H`. We may assume that `U` and `z` are contained in `S`, and that the commutators `[u, z]` with `u` in `U` are among the relators. To see this, let `P'` be the presentation with these letters and relators added, and for each new letter a relator that writes it as a word in `S`. The number `k` changes with the generating set, but stays positive. Let `a` be a rerouting for `P`. As in Section 0 of `detours-to-a-tree-have-logarithmic-length-proof` it gives a rerouting `a'` for `P'`, with broken share
at most `C e`. The word `a'(u, x)` is a product of at most `C` words `a(s, y)` or their inverses, with `y = gx` for `g` in a fixed finite set. So if `|a'(u, x)| > C l`, then `|a(s, y)| > l` for one of them. So a lower bound for `a'` gives one for `a`, with other constants.

Let `G` act freely on `(X, mu)`, let `a` be a rerouting with broken share at most `e`, and let `l >= 1`.

## 1. The tree seen from a point

Let `T` be the group `F` with the distance `d(v, w) = |v^(-1) w|`. This is the vertex set of a tree, and `F` acts on it from the left by isometries. For `x` in `X` we give each point `v` of `T` the label `v^(-1) x`, a point of the orbit `Gx`. For `s` in `S`

    (1)  the label of a(s, x) v, seen from sx, is the label of v, seen from x,

because `v^(-1) a(s, x)^(-1) s x = v^(-1) x`.

Let `m >= 1` and `w(x) = a(z^m, x)^(-1)`. Its label seen from `x` is `z^m x`. So `d(1, w(x)) = |a(z^m, x)| >= |z^m| >= k m`. Let `J(x)` be the geodesic in `T` from 1 to `w(x)`, `N(x)` its length, and `J'(x)` the set of the vertices on it whose distance from 1 is between `N(x)/3` and `2N(x)/3`.

**Lemma.** Let `u` be in `U`, and let `x` be a point such that `|a(u, x)| <= l`, `|a(u, z^m x)| <= l`, and `a([u, z^m], .)` is 1 on the closed path through `x`, `ux`, `z^m u x`, `z^m x`. Let `k m >= 30 l`. Then each of the sets `a(u, x) J'(x)` and `J'(ux)` has at most `6 l` elements that are not in the other one.

*Proof.* The set `g J(x)` with `g = a(u, x)` is the geodesic from `g` to `g w(x)`. The point `g` has distance at most `l` from 1. As the closed path is not broken,

    a(z^m, ux) a(u, x) = a(u, z^m x) a(z^m, x),   so   w(ux) = a(u, x) w(x) a(u, z^m x)^(-1).

So `d(g w(x), w(ux)) = |a(u, z^m x)| <= l`. So the ends of the geodesics `g J(x)` and `J(ux)` have distance at most `l`. In a tree every point of one of them with distance more than `l` from both of its ends lies on the other one, and its distances from the two starting points differ by at most `l`. The lengths `N = N(x)` and `N' = N(ux)` differ by at most `2l`. As `N/3 >= 10 l`, every point of
`g J'(x)` lies on `J(ux)`, and its distance from 1 is between `N/3 - l >= N'/3 - 5l/3` and `2N/3 + l <= 2N'/3 + 7l/3`. So at most `5l/3 + 7l/3 + 2 <= 6l` of these points are not in `J'(ux)`. The same holds with the roles exchanged. QED

## 2. Almost invariant vectors

From now on let `k m >= 30 l`, so that `J'(x)` is not empty. For `x` in `X` let `f(x, y)` for `y` in the orbit `Gx` be the square root of the share of the points of `J'(x)` whose label seen from `x` is `y`. So the sum over `y` of `f(x, y)^2` is 1. If `p` and `p'` are probability measures on a set and we map the set to another one, the distance of the square roots of the two measures in `l^2` does not increase. By (1) the image of `J'(x)` under labels from `x` is the image of
`a(u, x) J'(x)` under labels from `ux`. Under the assumptions of the lemma, both sets have at least `k m/3 - 1 >= k m/4` elements, and so

    (2)  sum over y of |f(ux, y) - f(x, y)|^2 <= C_1 l/(k m)

with a number `C_1`: for the uniform measures on finite sets `A, B` the sum of the absolute differences is at most `2 (|A - B|/|A| + |B - A|/|B|)`, and the square of the distance of the square roots is at most this sum.

Let `H` act on the square-integrable functions on the orbit relation of `G` by `(h f)(hx, y) = f(x, y)`. The function `f` is measurable, because `J'(x)` depends only on the word `w(x)`. By `(x, g) -> (x, gx)` this space is that of `X x G`, on which `h` acts by `(x, g) -> (hx, g h^(-1))`. So the representation of `H` is a multiple of its regular representation. As `H` is not amenable, there is `c_1 > 0`, which depends only on `H` and `U`, with

    (3)  max over u in U of |u f - f|^2 >= c_1 |f|^2 = c_1.

Let `b` be the maximum over `u` in `U` of `mu{x : |a(u, x)| > l}`. The closed path in the lemma bounds `m` 2-cells of relators `[u, z]`, so it is broken with probability at most `m e`. So the assumptions of the lemma fail with probability at most `2b + m e`, and then the left side of (2) is at most 2. So

    c_1 <= C_1 l/(k m) + 2 (2b + m e).

Let `m` be the smallest integer with `k m >= 30 l` and `C_1 l/(k m) <= c_1/3`. So `m <= C_2 l`. If `2 C_2 l e <= c_1/3`, then `4b >= c_1/3`. So with a suitable `c` we have `b >= c` for all `l` with `1 <= l <= c/e`. This proves the theorem. The mean total length is at least `l b`, with `l = c/e`.

## 3. The product of a free group with Z

The lower bound is the theorem, because `Z` is undistorted in the product. For the upper bound let `P` be the presentation with letters `s_1, ..., s_n, z` and the commutators `[s_i, z]`. Let `j >= 1` be an integer, let the free group act trivially on `Z/j` and `z` by adding 1, and let `X` be the product with a free action. For `x` over `t` in `{0, ..., j - 1}` put

    p_z(x) = z,   p_(s_i)(x) = z^t s_i z^(-t).

This leads from `x` to `s_i x`. If `t < j - 1`, the point `zx` lies over `t + 1`, and `p_(s_i)(zx) p_z(x) = z^(t+1) s_i z^(-t) = p_z(s_i x) p_(s_i)(x)`. So only the 2-cells over `t = j - 1` are broken, and the broken share is at most `n/j`. The mean total length is at most `1 + n (2j + 1)`. With `j` about `n/e` this gives the upper bound. QED
