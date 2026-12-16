---
rg: 2
id: kazhdan-groups-have-positive-tree-defect-proof
kind: route
title: Property (T) finds almost fixed centres in the trees, so the displacement can be lowered at every scale down to one edge, where almost invariant finite classes contradict the spectral gap
target: kazhdan-groups-have-positive-tree-defect
requires: []
---

## 0. Setting

The second statement follows from the first: if `td(P) = 0`, there are reroutings with arbitrarily small error on any given finite subset of `ker q` (Section 3.1 of the proof of
`broken-2-cells-at-least-second-l2-betti-number`).

Suppose the first statement is false. Then there are reroutings `a_n` over free actions of `G` on `(X_n, mu_n)` such that for every `w` in `ker q`

    err_n(w) = mu_n{x : a_n(w, x) is not 1} -> 0.

*Ergodic actions.* We may choose the `a_n` with `sum of err_n(w) < 2^(-n)` over the first `n` elements `w` of `ker q`. The error of a rerouting is the average of its errors on the ergodic components. So we can
restrict to one component and assume that every action is ergodic.

*Property (T).* There is `c > 0` such that for every unitary representation of `G`, with `P` the projection onto the invariant vectors,

    (1)  sum over s in S of |s v - v|^2  >=  c |v - P v|^2.

Let `A = 1/2 + (1/(4|S|)) (sum over s of s + s^(-1))` in the group ring. In every unitary representation `0 <= A <= 1`, and `<(1 - A) v, v> = (1/(4|S|)) sum |s v - v|^2`. So with
`b = 1 - c/(4|S|) < 1`

    (2)  |A^k v - P v| <= b^k |v|.

*Trees.* Let `T` be the Cayley tree of `F = F(S)` with edges from `v` to `vs`, as a metric space in which edges are intervals of length 1. `F` acts on it from the left, and
`d(u, v) = |u^(-1) v|` for vertices. The function `exp(-t d)` is a positive definite kernel on `T` for `t > 0` (Haagerup; it holds for all metric trees). So there are a real Hilbert space `V_t`, spanned by
unit vectors `[v]` for `v` in `T` with `<[v], [w]> = exp(-t d(v, w))`, and an orthogonal representation of `F` on `V_t` with `u[v] = [uv]`.

*Energy.* For a rerouting `a`, a Borel map `f : X -> T` and `t > 0` let

    D_s(x) = d( a(s, x) f(x), f(sx) ),     E_t(f) = sum over s of the integral of 1 - exp(-t D_s(x)) dmu(x),

and `m(t) = inf over f of E_t(f)`. For fixed `f` the function `t -> E_t(f)` is concave and increasing. So `m` is concave and increasing, hence continuous on `t > 0`. With `f = 1` one has `D_s(x) = |a(s, x)|`, which
is finite, so `m(t) -> 0` for `t -> 0`.

Fix `e = c/40000`; we may assume `c <= 1`. Write `m_n` for the function of `a_n`.

## 1. The scale of one edge: `m_n(1) > e`

Suppose `m(1) <= e` for a rerouting `a`. Choose `f` with `E_1(f) <= 2e`. As `min(1, D) <= 2 (1 - exp(-D))`, the sum over `s` of the integrals of `min(1, D_s)` is at most `4e`.

*Rounding.* For `u` in `(0, 1)` let `r_u : T -> F` fix the vertices and send a point at distance `y` from the first vertex of its edge, `0 < y < 1`, to the first vertex if `y < u` and to the second one otherwise.
This commutes with `F`. For points `p, p'` the set of `u` with `r_u(p)` different from `r_u(p')` has length at most `min(1, d(p, p'))`. This is clear if they lie on one edge. If they lie on different edges and have distance less
than 1, there is one vertex between them, and `p` is not rounded to it for a set of `u` of length at most its distance from it; the same for `p'`. So for some `u` the map `g = r_u f : X -> F` satisfies

    sum over s of mu{x : a(s, x) g(x) is not g(sx)} <= 4e.

*Finite classes.* Let `h(x) = g(x)^(-1) x`, where `F` acts through `q`. If `a(s, x) g(x) = g(sx)`, then `h(sx) = g(x)^(-1) a(s, x)^(-1) sx = g(x)^(-1) x = h(x)`. The number of points in `h^(-1)(y)` has integral

    sum over z in G of mu{y : h(zy) = y} = sum over z of mu{x : h(x) = z^(-1) x} = 1.

So it is finite almost everywhere, and almost every `x` has a finite class `[x] = {y in Gx : h(y) = h(x)}`.

*Contradiction.* Let `G` act on the set of pairs `(x, y)` with `y` in `Gx` by `z(x, y) = (zx, y)`. By `(x, z) -> (x, z^(-1) x)` this is the diagonal action on `X x G`, so the representation on square-integrable functions is
a multiple of the regular one. It has no invariant vectors because `G` is infinite. Let `v(x, y) = |[x]|^(-1/2)` if `y` is in `[x]`, and `0` otherwise. This is a unit vector. As `v(s^(-1) x, .)` and `v(x, .)` are equal if
`h(s^(-1) x) = h(x)`, and otherwise are orthogonal unit vectors, `sum |s v - v|^2 <= 2 . 4e = 8e`. By (1) this is at least `c`. So `e >= c/8`, a contradiction.

So `m_n(1) > e` for all `n`. As `m_n` is continuous and tends to 0 at 0, there is `t_n` in `(0, 1)` with `m_n(t_n) = e`. Choose `f_n` with `E_(t_n)(f_n) <= 2e` for `a_n`.

## 2. Almost fixed vectors

Let `F` act on the square-integrable maps `X_n -> V_(t_n)` by `(u v)(ux) = a_n(u, x) v(x)`. This is a unitary representation because `a_n` is a cocycle. Let `v_n(x) = [f_n(x)]`, a unit vector. Then
`|s v_n - v_n|^2` is the integral of `2 - 2 exp(-t_n D_s)`, so

    (3)  sum over s of |s v_n - v_n|^2 = 2 E_(t_n)(f_n) <= 4e.

For `u` in `F` put `Phi_n(u) = <u v_n, v_n>`. Pass to a subsequence for which `Phi_n(u)` converges to `Phi(u)` for every `u`. If `w` is in `ker q`, then `wx = x`, and `w` acts trivially on `v_n(x)` for all `x`
outside a set of measure `err_n(w)`. So `Phi(w) = 1`. So `Phi` is a positive definite function on `F` that is 1 on `ker q`, and it comes from a positive definite function on `G`. Let `v` be the cyclic vector of the
corresponding representation of `G`. By (1), (2), (3)

    |A^k v - v| <= |v - P v| <= (4e/c)^(1/2) = 1/100,     |s A^k v - A^k v| <= 2 b^k.

Here the first inequality holds because `A^k v - v = (A^k - 1)(v - P v)` and `0 <= A^k <= 1`. Write `A` also for the same sum in the group ring of `F`. The norms for `A^k v_n` are
finite combinations of values of `Phi_n`, so they converge to those for `A^k v`. So with `k = k_n` going to infinity slowly enough, the vectors `y_n = A^(k_n) v_n` satisfy, for large `n`,

    (4)  |y_n - v_n| <= 1/50,     |s y_n - y_n| -> 0 for all s in S,     |y_n(x)| <= 1 for all x.

The last statement holds because `y_n(x)` is an average of unit vectors `[p]`. We drop `n` where this causes no confusion.

## 3. The centres

*Height.* Let `M(x)` be the supremum over `p` in `T` of `<y(x), [p]>`. It lies in `[0, 1]`. As `F` acts by isometries, `|M(sx) - M(x)| <= |y(sx) - a(s, x) y(x)|`. By (4) and (1), applied to the action of `G`
on `L^2(X)`, which is ergodic, the variance of `M` tends to 0. And `M(x) >= <y(x), v(x)>`, with integral `<y, v> = (|y|^2 + 1 - |y - v|^2)/2 >= 0.97`. So the measure of `{M < 0.95}` tends to 0.

*Level sets.* For `0.79 <= l <= 0.91` let `T_l(x)` be the set of `p` in `T` with `<y(x), [p]> >= l`. It is closed. If `p` and `p'` are in it, then `|[p] + [p']| >= 2 l >= 1.58`, so
`2 + 2 exp(-t d(p, p')) >= 2.49` and `t d(p, p') <= 1.41`. So `T_l(x)` is compact (`S` is finite). If `M(x) >= 0.95`, it is not empty. Let `R_l(x)` be half its diameter and `z_l(x)` the midpoint of a longest
segment between two of its points. The midpoint does not depend on the choice, `T_l(x)` lies in the ball of radius `R_l(x)` around it, and `R_l(x) <= 1/t`.

*Nested sets.* Let `B` be contained in `C`, both compact and not empty in a tree, with midpoints `z_B, z_C` and radii `R_B, R_C`. Then `d(z_B, z_C) <= R_C - R_B`. For `z_B` is the midpoint of two points of `B`
at distance `2 R_B`, and the path from `z_C` to at least one of them passes through `z_B`. So this point has distance `d(z_C, z_B) + R_B` from `z_C`, and this is at most `R_C`.

*The centres hardly move.* By (4) there are `j = j_n -> 0` such that the measure of `{x : |y(sx) - a(s, x) y(x)| > j}` tends to 0 for all `s`. Let `x` be outside this set with `M(x), M(sx) >= 0.95`. Let
`C_l = a(s, x) T_l(x)`, the level set of `a(s, x) y(x)`, with midpoint `a(s, x) z_l(x)` and radius `R_l(x)`. Then for `0.8 <= l <= 0.9` and `j < 0.01`

    C_(l+j)  is in  T_l(sx),   which is in  C_(l-j).

By the statement on nested sets both `z_l(sx)` and `a(s, x) z_l(x)` have distance at most `R_(l-j)(x) - R_(l+j)(x)` from the midpoint of `C_(l-j)`. As `R_l(x)` does not increase with `l` and is at most `1/t`,

    integral over l from 0.8 to 0.9 of 2 (R_(l-j)(x) - R_(l+j)(x)) dl <= 4 j / t.

So for the maps `z_l`, with arbitrary values where `T_l(x)` is empty, the average over `l` in `[0.8, 0.9]` of `t D_s(x)` is at most `40 j`. Integrate over the good `x` and sum over `s`: for some `l` this gives at most `40 |S| j`. So

    E_(t_n)(z_l) <= 40 |S| j_n + (a quantity that tends to 0).

For large `n` this is less than `e = m_n(t_n)`, a contradiction. QED
