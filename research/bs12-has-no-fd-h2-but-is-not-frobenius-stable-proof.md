---
rg: 2
id: bs12-has-no-fd-h2-but-is-not-frobenius-stable-proof
kind: route
title: The Fox derivative of the relator is onto in every finite-dimensional unitary representation, but on permutation-like representations of odd order its smallest singular value tends to zero
target: bs12-has-no-fd-h2-but-is-not-frobenius-stable
requires: [frobenius-stability-forces-degree-two-gap]
---
Let `r = t a t^(-1) a^(-2)`. The Fox derivatives, evaluated in `B`, are

    dr/da = t + a^2 (- a^(-1) - a^(-2)) = t - 1 - a,        dr/dt = 1 - t a t^(-1) = 1 - a^2.

So for a unitary representation `V` the map `d : V^2 -> V` is `d(x, y) = (t - 1 - a) x + (1 - a^2) y`,
where `x` is the value at `a` and `y` the value at `t`. `H^2(B; V)` is a subspace of `V/d(V^2)`: a free resolution can be chosen with one generator `r` in degree 2. The adjoint is

    d^* w = ( (t^(-1) - 1 - a^(-1)) w, (1 - a^(-2)) w ).

**1.** Let `V` be finite-dimensional and `d^* w = 0`. As `t a t^(-1) = a^2`, squaring maps the finite
set of eigenvalues of `a` on `V` onto itself, so it permutes this set. So all eigenvalues of `a` have odd order. Now `a^2 w = w` gives
`a w = w`, since -1 is not an eigenvalue of `a`. Then `t^(-1) w = w + a^(-1) w = 2w`, and as `t` is unitary, `w = 0`. So `d` is
onto and `H^2(B; V) = 0`.

**2.** Suppose `B` is Frobenius stable. By item 1 of `frobenius-stability-forces-degree-two-gap` there is `C` such that
`dist(b, ker d) <= C ||d b||` for all finite-dimensional unitary `V` and `b in V^2`. (That claim uses a
presentation with formal inverse letters and positive relators. The statement does not depend on this:
see the remark at the end.) As `d` is onto, this gives `||w|| <= C ||d^* w||` for all `w in V`, after enlarging `C` to pass from maximum norms to
Euclidean norms: take `b` orthogonal to `ker d` with `d b = w`, then
`||w||^2 = <b, d^* w> <= C ||w|| ||d^* w||`. We show that this fails.

Let `m >= 2` and let `V` have the orthonormal basis `e_0, ..., e_(m-1)`, with indices modulo `m`. Put
`c_j = exp(2 pi i 2^j/(2^m - 1))`. This is well defined modulo `m`, and `c_j^2 = c_(j+1)`. Let `a e_j = c_j e_j` and
`t e_j = e_(j-1)`. Then `t a t^(-1) e_(j-1) = c_j e_(j-1) = c_(j-1)^2 e_(j-1)`, so this is a unitary representation of
`B`. Let `w = sum w_j e_j` with

    w_(m-1) = 1,     w_j = 2^(-j-1) for 0 <= j <= m-2.

We use `|1 - c_j| <= 2 pi 2^j/(2^m - 1) <= 4 pi 2^(j-m)` for `0 <= j <= m-1`, and write `*` for complex conjugation.
As `t^(-1) e_(j-1) = e_j`, the coefficient of `e_j` in `(t^(-1) - 1 - a^(-1)) w` is `w_(j-1) - (1 + c_j*) w_j`.

- For `j = 0` it is `1 - (1 + c_0*)/2 = (1 - c_0*)/2`, of absolute value at most `2 pi 2^(-m)`.
- For `1 <= j <= m-2` it is `2^(-j) - (1 + c_j*) 2^(-j-1) = 2^(-j-1)(1 - c_j*)`, at most `2 pi 2^(-m)`.
- For `j = m-1` it is `2^(-m+1) - (1 + c_(m-1)*)`. Since `c_(m-1)` is at angle
  `pi + pi/(2^m - 1)`, we have `|1 + c_(m-1)| <= pi/(2^m - 1)`. So it is at most `(2 + 2 pi) 2^(-m)`.

The coefficient of `e_j` in `(1 - a^(-2)) w` is `(1 - c_(j+1)*) w_j`. For `0 <= j <= m-2` it is at most
`4 pi 2^(j+1-m) 2^(-j-1) = 4 pi 2^(-m)`. For `j = m-1` it is at most `|1 - c_0| <= 4 pi 2^(-m)`. So
`||d^* w||` is at most a constant times `m^(1/2) 2^(-m)`, while `||w|| >= 1`. As `m` tends to infinity, this
contradicts `||w|| <= C ||d^* w||`. So `B` is not Frobenius stable. As stability of a finitely presented group is a
statement about all matrix sizes at once and does not depend on the presentation, this means that there are pairs
`(a_n, t_n)` with defect tending to 0 at a distance bounded below from all exact pairs of the same size.

**Remark on presentations.** Let `S = {a, t, A, T'}` with relators `r_1 = aA`, `r_2 = Aa`, `r_3 = tT'`, `r_4 = T't` and
`r_5 = t a T' A A`. Let `b = (x, y)` be given and extend it to `S` by `b(A) = - a^(-1) x` and `b(T') = - t^(-1) y`. Then the
derivative of `b` is 0 at `r_1, ..., r_4` and `d(x, y)` at `r_5`. The values of a 1-cocycle at `A` and `T'` are
determined in the same way by those at `a` and `t`. So the bound of the cited claim for this
presentation gives the bound for `d` used above. QED
