---
rg: 2
id: orthogonal-cone-angles-smooth-to-riemannian-pf
kind: route
title: The manifold is locally a hyperboloid in a product of Minkowski space and flat cones; round the cones off and use the Gauss equation
target: orthogonal-cone-angles-smooth-to-riemannian
requires: []
---

We treat the hyperbolic case; the Euclidean case is at the end. `n` is the dimension of `P`. Circles of length `2 pi` can be put into the round sphere, so we assume that all `C_i` are longer than `2 pi`. For `k > 1` let `C(k)` be the flat cone of angle `2 pi k`, with polar coordinates `rho >= 0`, `alpha` in `R/2 pi k Z` and the metric `d rho^2 + rho^2 d alpha^2`. We use the smooth coordinate `rho e^(i alpha/k)` on it.

## Step 1. The local model and the smooth structure

Let `x` be a point of `P` and `S^m * C_1 * ... * C_r` its space of directions, `C_i` of length `2 pi k_i`, so `m = n - 1 - 2r`. As `P` is made from finitely many polytopes, a small ball around `x` is isometric to a ball in the hyperbolic cone over this space. Let `M` be the Minkowski space with coordinates `q = (x_0, w)`, `w` in `R^(m+1)`, and `<q, q> = -x_0^2 + |w|^2`. Put

    N = M x C(k_1) x ... x C(k_r),      Phi = <q, q> + sum_i rho_i^2,      Y = { Phi = -1, x_0 > 0 }.       (1)

If all `k_i` are 1, then `Y` is the hyperboloid model of hyperbolic space. In general `Y` with the metric induced from `N` is the hyperbolic cone over `S^m * C_1 * ... * C_r`, with the cone point `o = (1, 0; 0, ..., 0)`: away from the singular points both are obtained from the hyperboloid by letting the angles `alpha_i` run over longer circles. So a ball `B(x)` around `x` is a ball around `o` in `Y`. The *sheets* at `x` are the `r` sets `rho_i = 0`. The singular points in `B(x)` are the points on the sheets, and `rho_i = sinh(distance to the i-th sheet)` near `x`.

*Another base point.* Let `y` be a point of `B(x)`. After a renumbering the sheets through `y` are the first `j`. Near `y` one has `rho_i > 0` for `i > j`. There the flat cone `C(k_i)` is locally the Euclidean plane. So near `y`

    N = M_y x C(k_1) x ... x C(k_j),      Phi = <q_y, q_y> + sum_(i <= j) rho_i^2,                            (2)

where `M_y` is a Minkowski space of dimension `m + 2 + 2(r - j)` with the linear coordinates `q_y = (q; plane coordinates of the C(k_i), i > j)`. The space of directions at `y` is the join of a round sphere with `C_1, ..., C_j`.

*Changes of charts.* Let `y` lie in `B(x)` and in `B(x')`. Both give a description (2) near `y`. The sheets through `y`, their numbers `k_i` and the functions `rho_i` are determined by the metric. Outside the sheets, with local plane coordinates `rho_i e^(i alpha_i)` on the factors, the change from one description to the other is an isometry between open sets of the hyperboloid, so locally it is given by a linear isometry `g` of the Minkowski space of dimension `n + 1`. It preserves the quadratic forms `rho_1^2, ..., rho_j^2` up to their order. So `g` maps the plane of the `i`-th factor to the plane of the corresponding factor, and the orthogonal complement `M_y` of these planes to `M_y`. The complement of the sheets near `y` is connected, so `g` is the same at all its points, up to the rotations that come from the choice of the local plane coordinates. So

(3) the two descriptions (2) differ by a linear isometry of `M_y`, a permutation of the factors `C(k_i)`, `i <= j`, and rotations and reflections of these factors.

These maps are smooth in the coordinates `q_y` and `rho_i e^(i alpha_i/k_i)`. In these coordinates `Y` is a smooth hypersurface, since `Phi` is a smooth function (`rho_i^2` is the square of the absolute value of the coordinate) and `x_0 != 0`. So `P` has a smooth structure. []

## Step 2. Rounding a cone off

**Lemma 1.** Let `k > 1` and `h > 0`. For every small `S > 0` there are a smooth rotationally symmetric metric `ds^2 + f(s)^2 d theta^2` on the plane with polar coordinates `s >= 0`, `theta` in `R/2 pi Z`, and a smooth function `psi(s)` on this plane, and a number `c` in `(0, S)`, such that

(a) for `s >= S`: `f(s) = k(s - c)` and `psi(s) = (s - c)^2/2`. So this part is the part `rho >= S - c` of the cone `C(k)`, with `rho = s - c`, `alpha = k theta`, and there `psi = rho^2/2`;
(b) the curvature is at most 0;
(c) the Hessian of `psi` is positive definite;
(d) for `s <= S`: `|psi| <= h`, `(psi')^2 <= h` and `(psi')^2/psi'' <= h`, and `s psi' <= h`.

*Proof.* First let `S = 1`. Choose a smooth nondecreasing function `f'` that is 1 near 0 and `k` for `s >= 1`, and `f(0) = 0`. For `s >= 1` this gives `f(s) = k(s - c)` with `c = (1/k) . integral over [0,1] of (k - f')`. So `0 < c < 1`. The curvature is `-f''/f <= 0`. Choose a smooth function `psi''` with values in `(0, 1]` that is constant near 0, is 1 for `s >= 1`, and has the integral `1 - c` over `[0, 1]`. This is possible as `0 < 1 - c < 1`. Let `psi'` be its integral from 0. Then `psi'(s) = s - c` for `s >= 1`. Let `psi` be the primitive of `psi'` that is `(s - c)^2/2` for `s >= 1`. Near 0 it is a constant plus a multiple of `s^2`, so it is smooth on the plane. The Hessian of `psi` is `psi'' ds^2 + psi' f f' d theta^2`. It is positive definite for `s > 0`, since `psi'`, `psi''`, `f`, `f'` are positive there, and at `s = 0` it is `psi''(0)` times the metric. For general `S` take `S f(s/S)`, `S^2 psi(s/S)` and `S c`. Then `psi`, `(psi')^2`, `(psi')^2/psi''` and `s psi'` are multiplied by `S^2`, if the argument is scaled too. On `[0, 1]` they are bounded. So (d) holds for small `S`. []

Write `C'(k)` for the plane with this metric, and `E' = psi'(s) d/ds` for the gradient of `psi`. In the part (a) it is `rho d/d rho`. Choose a diffeomorphism `t : C'(k) -> C(k)` of the form `(s, theta) -> (rho = t(s), alpha = k theta)`, smooth in the coordinates `s e^(i theta)` and `rho e^(i alpha/k)`, with `t(s) = s - c` for `s >= S`; for instance `t(s) = b s` near 0 with a small `b > 0`, and `t' > 0`. For the scale `S` take `S t(s/S)`. So we may also assume `s <= S` implies `t(s) <= S`.

## Step 3. The new metric

Only finitely many numbers `k` occur, since `P` is compact. Fix `h = 1/(8n)`. Cover `P` by finitely many balls of half the radius of balls `B(x_a)` as in Step 1. Choose `S` so small that Lemma 1 holds for all `k` that occur, and that for every `y` in one of the smaller balls all sheets at distance at most `2S` from `y` are among the sheets at `x_a`. Choose `f`, `psi` and `t` once for every number `k`. For a point `y` use the description (1) at a point `x_a`, and put

    N' = M x C'(k_1) x ... x C'(k_r),      Phi' = <q, q> + sum_i 2 psi_i,      Y' = { Phi' = -1, x_0 > 0 }.     (4)

Let `T : N' -> N` be the identity on `M` and `t` on the other factors, and let `R` map a point of `N` with `Phi < 0` to the point `(-Phi)^(-1/2) .` (this point) of `{ Phi = -1 }`, where a number multiplies `q` and all `rho_i` and fixes the angles.

**`R T : Y' -> Y` is a diffeomorphism near the points in question.** Let `v` be a point of `Y`. The points of `N` that `R` maps to `v` are `lambda v`, `lambda > 0`. We look for `lambda` with `Phi'(T^(-1)(lambda v)) = -1`. We have `Phi'(T^(-1)(lambda v)) = lambda^2 <q, q> + sum_i 2 psi_i(t^(-1)(lambda rho_i))`. For the factors with `lambda rho_i >= S - c_i` the summand is `lambda^2 rho_i^2`, and otherwise it has absolute value at most `2h`, and its derivative with respect to `log lambda` is `2 psi_i' . rho/t'`, taken at `s = t^(-1)(lambda rho_i)`, where `rho = t(s)`. This is at most a constant (for the function `t` at scale 1) times `S^2`; make `S` so small that it is at most `2h`. The sum of all terms of the first kind is `lambda^2 (<q, q> + sum' rho_i^2) = lambda^2 (-1 - sum'' rho_i^2)`, where `sum''` is over the other factors. So the function of `lambda` differs from `-lambda^2` by at most `1/4 + (small)`, its derivative with respect to `log lambda` is negative for `lambda` in `[1/2, 2]`, and it takes the value `-1` for exactly one `lambda` in this interval. It is `1 + O(S^2)`. For `lambda <= 1/2` the function is above `-1`, and for `lambda >= 2` it is below `-1`, so this is the only `lambda > 0`. Also `Phi(T(y')) < 0` for `y'` in `Y'`, since `Phi(T(y'))` differs from `Phi'(y') = -1` by at most `r(S^2 + 2h)`, so `R` is defined on `T(Y')`. This `lambda` depends smoothly on `v`. So `R T` has a smooth inverse `J : Y -> Y'`.

**Definition.** The new metric on `P` near `y` is the pull-back under `J` of the metric that `N'` induces on `Y'`.

*It does not depend on the choices.* First, a factor can be moved. If `s_i >= S` near the point in question, then `C'(k_i)` and `C(k_i)` are the same there, `t` is the identity, and `2 psi_i = rho_i^2`. So one may move this factor to the Minkowski space as in (2), in `N` and in `N'`, without changing `T`, `R`, `Phi'` or `J`.

Now let `y` lie in two of the smaller balls, with centres `x_a` and `x_b`. Let `A` be a large constant that depends only on `n`. Among the intervals `(S, AS), (AS, A^2 S), ..., (A^n S, A^(n+1) S)` there is one, `(D, AD)`, that does not contain the distance from `y` to any sheet, since there are at most `n/2` sheets near `y`. (We choose `S` so small that all these lengths are small compared with the radii of the balls; then the sheets at distance at most `A^(n+1) S` from `y` are the same in both balls, as sets near `y`.) Let the first `j` sheets be those at distance at most `D`. In the coordinates of (1) for `x_a`, put `rho_1 = ... = rho_j = 0` and divide by the length. This gives a point `y*` on these `j` sheets whose distance from `y` is at most a constant, which depends on `n` only, times `D`. If `A` is large, the ball `B*` of radius `AD/2` around `y*` contains `y` and meets no other sheet. So the descriptions (2) for `x_a` and for `x_b`, with these `j` sheets, are valid on all of `B*`. (For `i > j` the angle `alpha_i` varies by less than `pi` on `B*`, because the radius is smaller than the distance from `y*` to the `i`-th sheet. So the `i`-th factor can be read as a plane there.) Near `y*` they differ by a map as in (3). The part of `B*` outside the sheets is connected, and an isometry of a connected Riemannian manifold is determined by what it does near one point (also near a point of the closure, as here). So they differ by the same map on all of `B*`, in particular near `y`. All other sheets have distance at least `AD > 2S` from `y`, so their factors can be moved. The maps in (3) act on `N` and on `N'`, preserve `Phi` and `Phi'`, and commute with `T` and `R`. So they commute with `J` and preserve the metric of `Y'`.

*It is the old metric away from the singular set.* If all `s_i >= S`, then `N' = N`, `Phi' = Phi` and `J` is the identity. The points where this fails have distance at most a constant times `S` from the singular set.

## Step 4. The curvature

Let `X = (a, b; c_1, ..., c_r)` be a tangent vector of `N'` at a point of `Y'`, with `a` in the direction of `x_0`, `b` in the direction of `w` and `c_i` tangent to `C'(k_i)`. It is tangent to `Y'` if and only if

    x_0 a = w . b + sum_i d psi_i(c_i).                                                                    (5)

Let `G_i` be one of two positive definite forms on the tangent plane of `C'(k_i)`: the metric, or the Hessian of `psi_i`. Let `|d psi_i|^2` be the square of the norm of `d psi_i` with respect to `G_i`. In the first case this is `(psi_i')^2`, in the second case `(psi_i')^2/psi_i''`. For `s_i >= S` both are `rho_i^2 = 2 psi_i`. For `s_i <= S` both are at most `h`, and `2 psi_i >= -2h`. So in all cases

    |d psi_i|^2 <= 2 psi_i + 3h.                                                                            (6)

By (5), the inequality of Cauchy and Schwarz, (6) and `x_0^2 = 1 + |w|^2 + sum_i 2 psi_i`,

    x_0^2 a^2 <= (|w|^2 + sum_i |d psi_i|^2)(|b|^2 + sum_i G_i(c_i, c_i)) <= (x_0^2 - 1 + 3hr)(|b|^2 + sum_i G_i(c_i, c_i)).

As `3hr < 1` and `x_0^2 > 0`, this gives, for every tangent vector `X != 0` of `Y'`,

    -a^2 + |b|^2 + sum_i G_i(c_i, c_i) > 0.                                                                 (7)

*(If the second bracket is 0, then `b = 0` and all `c_i = 0`, so `a = 0` by (5).)* With `G_i` = metric, (7) says that `Y'` is spacelike, so its induced metric is Riemannian. The gradient of `Phi'/2` in `N'` is `(q; E'_1, ..., E'_r)`. It is orthogonal to `Y'` and timelike. The Hessian of `Phi'/2` on `N'` is `-a^2 + |b|^2 + sum_i Hess psi_i (c_i, c_i)`. With `G_i = Hess psi_i`, (7) says that it is positive definite on the tangent spaces of `Y'`. The second fundamental form `II` of `Y'` with respect to the unit normal is this Hessian divided by the length of the gradient, up to sign. So `II` is definite.

The Gauss equation for a spacelike hypersurface with timelike unit normal says, for orthonormal tangent vectors `X, Z`,

    K(X, Z) = R'(X, Z, Z, X) - ( II(X, X) II(Z, Z) - II(X, Z)^2 ),                                          (8)

where `R'` is the curvature tensor of `N'`. (For the hyperboloid in Minkowski space, `II` is the metric up to sign and `K = -1`.) `N'` is the product of a flat space and the surfaces `C'(k_i)`, so `R'(X, Z, Z, X)` is the sum over `i` of the curvature of `C'(k_i)` times the square of the area spanned by the components of `X` and `Z`. By (b) this is at most 0. The bracket in (8) is positive, since `II` is definite. So `K < 0`. []

## The Euclidean case

Now a small ball is a ball in `N = R^(m+1) x C(k_1) x ... x C(k_r)`. The new metric is the pull-back under `T^(-1)` of the metric of `N' = R^(m+1) x C'(k_1) x ... x C'(k_r)`. It does not depend on the choices, for the same reason as in Step 3 (in (3) the linear isometry of `M_y` becomes an isometry of the Euclidean factor, and `y*` is found by putting `rho_1 = ... = rho_j = 0`, without dividing), and it has nonpositive curvature by (b). []
