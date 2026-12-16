---
rg: 2
id: l56-l57-not-qi-via-burgers-blow-up
kind: route
title: Rescale the a-coordinate of a quasi-isometry on the planes of b and c; the limit is a continuous Burgers solution that is not constant or loses energy
target: nilpotent-l56-and-l57-are-not-quasi-isometric
requires: []
---
`G` and `H` are as in the target. Suppose there is a quasi-isometry `f : G -> H`. We derive a contradiction. `C`, `C_1`, ... are constants that depend only on `f`.

## 1. Coordinates

On `R^5` with coordinates `(U,V,W,Y,Z)` put

- `alpha = dU`, `beta = dV`, `gamma = dW - U dV`, `delta = dY - U dW + (1/2)U^2 dV`,
- `eps_G = dZ - U dY + (1/2)U^2 dW - (1/6)U^3 dV`, and `eps_H = eps_G - V dW`.

Then `d gamma = -alpha^beta`, `d delta = -alpha^gamma`, `d eps_G = -alpha^delta`, `d eps_H = -alpha^delta - beta^gamma`. The maps

`(U,V,W,Y,Z) -> (u+U, v+V, w+W+uV, y+Y+uW+(1/2)u^2 V, z+Z+uY+(1/2)u^2 W+(1/6)u^3 V)`

preserve `alpha, beta, gamma, delta, eps_G`. If `vW + uvV + (1/2)uV^2` is added to the last coordinate, they preserve `alpha, beta, gamma, delta, eps_H`. So these maps are the left translations of two group structures on `R^5` with identity 0, and by the structure equations the groups are `G` and `H`. The basis `a, b, c, d, e` is dual to the forms at 0.
In both groups, for `g_i = (U_i, V_i, W_i, ...)`,

(1) `U(g_1^-1 g_2) = U_2 - U_1`, `V(g_1^-1 g_2) = V_2 - V_1`, `W(g_1^-1 g_2) = W_2 - W_1 - U_1 (V_2 - V_1)`.

In `G` we write `b^t c^x = (0,t,x,0,0)`; these elements form a subgroup `P` isomorphic to `R^2`. Let `A = {U = 0}` in `G`. It is the abelian normal subgroup `exp<b,c,d,e>`, and the coordinates `V,W,Y,Z` are additive on it.

Take the left-invariant Riemannian metrics for which the forms above are orthonormal, let `D` be the distance and `|g| = D(1,g)`. Then in both groups

(2) `|U(g)| <= |g|`, `|V(g)| <= |g|`, `|W(g)| <= |g| + |g|^2`, and in `G`: `|b^t c^x| <= C(1 + |t| + |x|^(1/2))`.

The first three follow by integrating `dU = alpha`, `dV = beta`, `dW = gamma + U dV` along a shortest path from 1.

**Smoothing.** We may assume that `f` is smooth and that `f^*` of each of the five forms of `H` has coefficients bounded by a constant with respect to the five forms of `G`. Indeed, given finitely many points `h_i` of `H` with weights `w_i >= 0` of sum 1, there is a unique `m` in `H` for which the weighted means of all five coordinates of `m^-1 h_i` vanish: the
coordinates of `m` are found one after the other, because the k-th coordinate of `m^-1 h` is `(k-th coordinate of h) - (k-th coordinate of m)` plus a polynomial in the other coordinates of index less than `k`. The point `m` depends smoothly on the data and is equivariant under left translations of `H`. Take a lattice `L` of `G` and a smooth partition of unity
`chi(l^-1 g)`, `l` in `L`, with `chi` of compact support. Replace `f(g)` by the point `m` for the points `f(l)` with weights `chi(l^-1 g)`. For `g` near `l_0` move `f(l_0)` to 1 by a left translation; the finitely many data then lie in a fixed compact set. So the new map is smooth with bounded derivative and at bounded distance from `f`.

## 2. Bilipschitz maps of the asymptotic cone

`G` has the automorphisms `S_r(U,V,W,Y,Z) = (rU, rV, r^2 W, r^3 Y, r^4 Z)`, `r > 0`. Let `D_c` be the Carnot-Caratheodory distance on `G` for the orthonormal horizontal frame `a, b`, and `|g|_c = D_c(1,g)`. As in (2), `|U|, |V| <= |g|_c` and `|W| <= |g|_c^2`. Also `|b^t|_c = |t|` and `|a^s|_c = |s|`.

**Lemma 1.** Let `F : G -> G` be a bijection with `F(1) = 1` that is `C`-bilipschitz for `D_c`. Then:

1. `U(F(z)) = s(U(z))` for a `C`-bilipschitz homeomorphism `s` of `R` with `s(0) = 0`. In particular `U(F(y)) = 0` for `y` in `A`.
2. `F(z b^t) = F(z) b^(v_z(t))` for all `z` in `G`, with a `C`-bilipschitz homeomorphism `v_z` of `R`, `v_z(0) = 0`.
3. For every `y` in `A` the function `x -> W(F(y c^x))` is strictly monotone, and `C^-2 |x| <= |W(F(y c^x)) - W(F(y))| <= C^2 |x|`.

*Proof.* (1) By Pansu's theorem `F` is differentiable almost everywhere, and the derivative is a graded endomorphism of the Lie algebra of `G`, injective because `F` is bilipschitz, so a graded automorphism. It maps `c` to a multiple of `c`. The line `Rb` consists of the `x` in the span of `a, b` with `[x,c] = 0`, so it is mapped to itself. Hence the derivative of `U o F` in the direction `b` is 0 almost everywhere. `U o F` is Lipschitz
along the lines `z b^t`. By Fubini it is constant on almost all of these lines, and by continuity on all. So `U o F` is invariant under right multiplication by all `b^t`. For all real `t, sigma`

`z b^-t a^sigma b^t = z a^sigma exp(t sigma c - (1/2) t sigma^2 d + (1/6) t sigma^3 e)`.

By the invariance, the values of `U o F` at `z b^-t a^sigma b^t` and at `z` are those at `z b^-t a^sigma` and at `z b^-t`, so they differ by at most `C|sigma|`. Let `sigma -> 0` with `t sigma = x` fixed. The points tend to `z c^x`, so `U(F(z c^x)) = U(F(z))`. In the same way `z c^-t a^sigma c^t = z a^sigma exp(t sigma d - (1/2) t sigma^2 e)` gives invariance under all
`exp(xd)`, and then `z exp(-td) a^sigma exp(td) = z a^sigma exp(t sigma e)` gives invariance under all `exp(xe)`. So `U o F` is constant on the cosets `zA`, which are the level sets of `U`. This gives `s`. It is `C`-Lipschitz because `|a^sigma|_c = |sigma|`. The same holds for `F^-1`, with the inverse function.

(2) The curve `t -> F(z b^t)` is Lipschitz for `D_c`, so it is absolutely continuous with horizontal tangent for almost all `t`. `U` is constant on it by (1), so the tangent is a multiple of `b`, and the curve stays in `F(z) b^R`. The rest follows from `D_c(g b^t, g b^t') = |t - t'|`.

(3) A curve that is Lipschitz for `D_c` is horizontal almost everywhere, so along it `dW = U dV`. Let `y` be in `A`, `sigma > 0` and `t = x/sigma`. Follow the path that starts at `y` and goes along `a^sigma`, then `b^t`, then `a^-sigma`, then `b^-t`, and look at the coordinate `W` along its image under `F`.

- On the two pieces in the direction `a` we have `|U| <= C sigma` by (1), and the length of the image is at most `C sigma`. So `W` changes by at most `C^2 sigma^2` on each.
- On the first piece in the direction `b` we have `U = s(sigma)`, and `V` changes by `v_z(t)` with `z = y a^sigma`, by (2). So `W` changes by exactly `s(sigma) v_z(t)`.
- On the last piece `U = 0`, so `W` does not change.

Since `a^sigma b^t a^-sigma = exp(t(b + sigma c + (1/2)sigma^2 d + (1/6)sigma^3 e))`, the end point is `y exp(xc + (1/2) x sigma d + (1/6) x sigma^2 e)`. Let `sigma -> 0`:

`W(F(y c^x)) - W(F(y)) = lim s(sigma) v_(y a^sigma)(x/sigma)`.

The absolute value of `s(sigma) v_(y a^sigma)(x/sigma)` is between `C^-2|x|` and `C^2|x|`. Its sign is `sgn(x)` times the sign of `s` on the positive half-line times the sign of `v_z(1)`; the last sign does not depend on `z`, since `v_z(1) = V(F(z)^-1 F(zb))` is continuous in `z` and never 0. So for `x != 0` the difference `W(F(y c^x)) - W(F(y))` has the stated size, and a sign
that depends only on the sign of `x`, not on `y`. Applied to the points `y c^(x_1)` this gives monotonicity. QED

**Lemma 2.** Let `z_k` be in `G` and `rho_k -> infinity`. After passing to a subsequence, the maps `F_k(g) = S_(1/rho_k)( f(z_k)^-1 f(z_k S_(rho_k)(g)) )` converge, uniformly on compact sets, to a map `F` as in Lemma 1, with a constant `C` that depends only on `f`. (`S_r` acts on `H` as a map of coordinates; it is not an automorphism of `H`.)

*Proof.* This is the usual passage to asymptotic cones. The point is that `D_r(g,h) = (1/r) D(S_r g, S_r h)` converges to `D_c(g,h)` as `r -> infinity`, uniformly on compact sets, for `G` and for `H`. This is a case of Pansu's theorem on asymptotic cones. In these coordinates it can be seen directly. `D_r` is the distance of the Riemannian metric with the orthonormal forms
`alpha, beta, r gamma, r^2 delta, r^3 eps`, where `eps = eps_G` for `G` and `eps = eps_G - (1/r) V dW` for `H`. Let `g, h` stay in a compact set. Take a path from `g` to `h` of bounded length for `D_r`, and the path from `g` that is horizontal in `G` and has the same `alpha`, `beta`. Along the first path `gamma`, `delta` and `eps_G` have integrals `O(1/r)`, so the end points
differ by `O(1/r)` in the coordinates, hence by `O(r^(-1/4))` in `D_c`. So `D_c <= D_r + o(1)`. Conversely take a horizontal path in `G` from `g` to `h` and the path from `g` with the same `alpha`, `beta` and with `gamma = delta = eps = 0`. Its length for `D_r` is the same. Its end point differs from `h` at most in the last coordinate, by `O(1/r)`. This is `O(r^3)` before rescaling, which is
`O(r^(3/4))` in `D`, because `e` is a central fourfold commutator, and so `O(r^(-1/4))` in `D_r`. So `D_r <= D_c + o(1)`.

Hence the `F_k` are bilipschitz up to additive errors that tend to 0, and Arzela-Ascoli applies. The same argument for a quasi-inverse of `f` gives an inverse of `F`. QED

## 3. The growth function of the a-coordinate

For `z` in `G` let `f_z(t,x) = f(z)^-1 f(z b^t c^x)`, a map from `R^2` to `H`, and write `U = U_z, V, W, Y, Z` for its coordinates as functions of `(t,x)`. Put

`p = dW - U dV`, `q = dY - U dW + (1/2)U^2 dV`, `r = dZ - U dY + (1/2)U^2 dW - (1/6)U^3 dV - V dW`.

The map `f_z` is `f` on the plane `zP`, followed by a left translation of `H`, so these are the pullbacks of `gamma, delta, eps_H` under `f`. The vectors `b` and `c` are tangent to the plane and orthonormal, so the coefficients of `dU, dV, p, q, r` with respect to `dt, dx` are bounded by a constant, uniformly in `z`. The structure equations give

(3) `dp = -dU^dV`, `dq = -dU^p`, `dr = -dU^q - dV^p`.

By (1), `U_z(t,x) = U(f(z b^t c^x)) - U(f(z))`. So increments of `U_z` are values of other functions `U_z'`.

For `T, S >= 1` let `E(T,S)` be the supremum of `|U_z(t,x)|` over all `z` in `G`, `|t| <= T` and `|x| <= TS`.

- (E1) `E(T,S) <= C_1 (T + (TS)^(1/2))`, by (2) and because `f` is Lipschitz.
- (E2) If `E(T,S) <= S` and `S' >= S`, then `E(T,S') <= 2S'`: go to `(t,x)` in at most `S'/S + 1` steps, in each of which `x` changes by at most `TS`, and `t` changes only in the first.
- (E3) For every `eta` in `(0,1]` there is a `T(eta) >= 1/eta` with `E(T, eta T) <= eta T` for `T >= T(eta)`. Otherwise there are `z_k`, `T_k -> infinity`, `|t_k| <= T_k`, `|x_k| <= eta T_k^2` with `|U_(z_k)(t_k,x_k)| > eta T_k`. Lemma 2 with `rho_k = T_k` gives a map `F` and a point `y` of `A`, a limit of the points `b^(t_k/T_k) c^(x_k/T_k^2)`, with `|U(F(y))| >= eta`. This
  contradicts Lemma 1(1).

Let `s(T)` be the infimum of all `S >= 1` with `E(T,S) <= S`. By (E1) it is finite and locally bounded, it is nondecreasing in `T`, and `s(T)/T -> 0` by (E3). By (E2) and the definition

(4) `E(T,S) <= 2S` for all `S >= s(T)`, and `E(T,S) > S` for `1 <= S < s(T)`.

(For `S = s(T)` use values slightly larger than `s(T)`.) Put `M(T) = max(s(T), T^(1/2))` for `T >= 1`. This is nondecreasing and `M(T)/T -> 0`.

**Choice of scales.** There are `T_k -> infinity` such that

(5) `M(R T_k) <= e R M(T_k)` for all `R >= 1`, and `M(theta T_k) <= e^2 theta^(1/4) M(T_k)` for `1/T_k <= theta <= 1`.

Proof. Let `m(tau) = log M(e^tau)` for `tau >= 0`. Then `m(tau) - tau/4 -> infinity` and `m(tau) - tau -> -infinity`. Given `N`, let `tau_0` in `[0,N]` be such that `m(tau) - tau/4 <= m(tau_0) - tau_0/4 + 1` for all `tau` in `[0,N]`; `tau_0 -> infinity` as `N -> infinity`. Let `tau_1 >= tau_0` be such that `m(tau) - tau <= m(tau_1) - tau_1 + 1` for all `tau >= tau_0`. Put
`T = e^(tau_1)`. For `tau >= tau_1` this is the first inequality of (5). For `tau_0 <= tau <= tau_1` we get `m(tau) <= m(tau_1) - (tau_1 - tau) + 1`. For `tau <= tau_0` we get `m(tau) <= m(tau_0) - (tau_0 - tau)/4 + 1 <= m(tau_1) - (tau_1 - tau_0) + 1 - (tau_0 - tau)/4 + 1`. In both cases `m(tau) <= m(tau_1) - (tau_1 - tau)/4 + 2`, the second inequality. QED

Put `S_k = M(T_k)`. Then `S_k -> infinity`, `S_k/T_k -> 0`, and `kappa_k = T_k/S_k^2` is in `(0,1]`. Pass to a subsequence with `kappa_k -> kappa` in `[0,1]`. If `S_k = s(T_k)`, then for large `k` we have `1 <= S_k/2 < s(T_k)`, and by (4) we can choose `z_k` with

(6) `|U_(z_k)(t,x)| > S_k/2` for some `|t| <= T_k`, `|x| <= T_k S_k/2`.

If `S_k > s(T_k)`, let `z_k` be arbitrary; then `S_k = T_k^(1/2)` and `kappa_k = 1`.

## 4. The limit

Use the coordinates `t = T_k t'`, `x = T_k S_k x'` on the plane, and for `z = z_k` put

`u_k = U/S_k`, `V_k = V/T_k`, `W_k = W/(T_k S_k)`, `Y_k = Y/(T_k S_k^2)`,

as functions of `(t',x')`. All of them vanish at `(0,0)`. After passing to a subsequence the following holds, uniformly on compact sets.

**(a) `u_k` converges to a continuous function `u`.** Let `R >= 1`. By (5), `e R S_k >= s(R T_k)`, so by (4) `|u_k| <= 2eR` for `|t'| <= R`, `|x'| <= R^2`. For `1/T_k <= theta <= 1` we have `e^2 theta^(1/4) S_k >= M(theta T_k)`, so by (4), applied to increments, `u_k` changes by at most `2 e^2 theta^(1/4)` when `t'` changes by at most `theta` and `x'` by at most `theta^(5/4)`.
Since `1/T_k -> 0`, the `u_k` are equicontinuous up to errors that tend to 0, and Arzela-Ascoli applies.

**(b) `V_k(t',x')` converges to `v(t')`, where `v` is a homeomorphism of `R`.** On compact sets `|x| = O(T_k S_k) = o(T_k^2)`, so by (1) and (2) `|V(t,x) - V(t,0)| <= C(1 + |x|^(1/2)) = o(T_k)`. By Lemma 2 with `rho_k = T_k` and Lemma 1(2) with `z = 1`, `V(t,0)/T_k` converges to `v_1(t')`.

**(c) `W_k` converges to a continuous function `w`, and for every `t'` the function `w(t',.)` is a homeomorphism of `R`.** Since `dW = p + U dV`, on a compact set `W` changes by at most `C(1 + S_k)|Delta t|` in the direction `t`, so `W_k` is Lipschitz in `t'`, uniformly in `k`. For the direction `x` let `g_i = f_(z_k)(t,x_i)` and `h = g_1^-1 g_2 = f_z'(0, x_2 - x_1)` with
`z' = z_k b^t c^(x_1)`. By (1), `W(g_2) - W(g_1) = W(h) + U(g_1)(V(g_2) - V(g_1))`. The last product is at most `C S_k (1 + |x_2 - x_1|^(1/2))`, which is `o(T_k S_k)` because `S_k/T_k -> 0`. By (2), `|W(h)| <= C(1 + |x_2 - x_1|)`. So the `W_k` are equicontinuous up to errors that tend to 0, and a limit `w` exists. Moreover `w(t',x_2') - w(t',x_1')` is the limit of
`W(h)/(T_k S_k)`. Apply Lemma 2 with the base points `z'` and `rho_k = (T_k S_k)^(1/2)`, and Lemma 1(3) with `y = 1`, for fixed `t', x_1', x_2'` and a further subsequence, which may depend on them; the constant does not. So the absolute value of the limit is between `C^-2|x_2' - x_1'|` and `C^2|x_2' - x_1'|`. So `w(t',.)` is continuous, injective and proper.

By (b) and (c), `Psi(t',x') = (v(t'), w(t',x'))` is a homeomorphism of `R^2`, and `Phi_k = (V_k, W_k)` converges to `Psi` uniformly on compact sets. Let `g = u o Psi^-1`, a continuous function on `R^2`. Then

(7) `u_k - g o Phi_k -> 0` uniformly on compact sets.

## 5. Two conservation laws

Let `phi` be a smooth function of compact support on `R^2`, with variables `(V,W)`. Let `K` be a closed disc in the `(t',x')`-plane whose interior contains `Psi^-1(supp phi)`. For large `k` the function `phi_k = phi o Phi_k` vanishes near the boundary of `K`, and for every continuous function `h` on `R^2` whose support is contained in that of `phi`

(8) `int_K (h o Phi_k) dV_k^dW_k = n int h dV dW`,

where `n = +1` or `-1` is the degree of `Psi`. Put

`p_k = p/(T_k S_k)`, `q_k = q/(T_k S_k^2)`, `r_k = r/(T_k S_k^3)`.

Then `dW_k = p_k + u_k dV_k`, `dY_k - u_k dW_k + (1/2)u_k^2 dV_k = q_k`, and by (3)

`dq_k = -du_k^p_k`, `du_k^q_k = -dr_k - kappa_k dV_k^dW_k`,

because `dV^p = dV^dW = T_k^2 S_k dV_k^dW_k`. Forms on `K` are measured by their coefficients with respect to `dt'` and `dx'`. As `dt^dx = T_k^2 S_k dt'^dx'` and `dV, p, q, r` are bounded with respect to `dt, dx`, we get on `K`

(9) `dV_k^dW_k = O(1)`, `dV_k^q_k = O(1/S_k)`, `p_k^q_k = O(1/S_k^2)`, `dV_k^r_k = O(1/S_k^2)`, `p_k^r_k = O(1/S_k^3)`.

Since `d phi_k = phi_V dV_k + phi_W (p_k + u_k dV_k)` and `u_k` is bounded on `K`, the forms `d phi_k^q_k`, `u_k d phi_k^q_k` and `d phi_k^r_k` tend to 0 uniformly on `K`.

**First law.** Let `A_1 = u_k dW_k - (1/2)u_k^2 dV_k = dY_k - q_k`. By Stokes, `int_K d phi_k^A_1 = -int_K d phi_k^q_k -> 0`. On the other hand `d phi_k^A_1 = (phi_V u_k + (1/2) phi_W u_k^2) dV_k^dW_k`. By (7), (8) and (9), in the limit

(10) `int (phi_V g + (1/2) phi_W g^2) dV dW = 0`.

**Second law.** Let `A_2 = (1/2)u_k^2 dW_k - (1/3)u_k^3 dV_k`. Then `dA_2 = u_k du_k^p_k = -u_k dq_k = -d(u_k q_k) + du_k^q_k = -d(u_k q_k + r_k) - kappa_k dV_k^dW_k`. By Stokes `int_K d phi_k^A_2 = -int_K phi_k dA_2 = -int_K d phi_k^(u_k q_k + r_k) + kappa_k int_K phi_k dV_k^dW_k`. Here `d phi_k^A_2 = ((1/2) phi_V u_k^2 + (1/3) phi_W u_k^3) dV_k^dW_k`. In the limit

(11) `int ((1/2) phi_V g^2 + (1/3) phi_W g^3) dV dW = kappa int phi dV dW`.

The number `kappa` comes from the term `dV^p` in (3), that is, from the bracket `[b,c] = e` of `H`.

## 6. Continuous solutions of Burgers' equation on the plane

**Lemma 3.** A continuous function `g` on `R^2` that satisfies (10) for all `phi` is constant.

*Proof* (the argument is due to Dafermos). (10) says that `g_V + (g^2/2)_W = 0` in the sense of distributions. Through every point there is, by Peano, a curve `W = xi(V)`, defined for `V` in an open interval, with `xi' = g(V, xi)`. For `eps > 0` integrate the equation over the region between the curves `xi` and `xi + eps`; this is allowed for continuous `g` (mollify `g` and `g^2`, use Green's formula, and pass to the limit). It gives

`(d/dV) int_xi^(xi+eps) g(V,W) dW = xi'(g_+ - g_0) - (1/2)(g_+^2 - g_0^2) = -(1/2)(g_+ - g_0)^2 <= 0`, with `g_0 = g(V,xi(V))`, `g_+ = g(V, xi(V)+eps)`,

where the derivative is understood in the integrated sense. Divide by `eps` and let `eps -> 0`: `g(V, xi(V))` is nonincreasing in `V`. The same computation for the interval from `xi - eps` to `xi` has the sign `+`, so `g(V, xi(V))` is nondecreasing. Hence `g` is constant along `xi`, and `xi` is a segment of a straight line of slope `g`. Take a maximal such segment. If it had an end point, the same argument at that point, where `g` has the same value by continuity, would extend it. So it is a whole line, on which `g` is
constant. Two such lines with different slopes would meet, and `g` would have two values at the intersection. So all slopes are equal. QED

## 7. End of the proof

By (10) and Lemma 3, `g` is constant. Then the left side of (11) is 0 for all `phi`, so `kappa = 0`. Hence `kappa_k < 1` for large `k`, so `S_k = s(T_k)` and (6) holds. It gives a point of the compact set `|t'| <= 1`, `|x'| <= 1/2` at which `|u| >= 1/2`. But `u = g o Psi` is constant and `u(0,0) = 0`. This is a contradiction. QED

**What is used from the literature.** Pansu's theorem on the asymptotic cones of nilpotent groups (*Croissance des boules et des geodesiques fermees dans les nilvarietes*, Ergodic Theory Dynam. Systems 3 (1983), 415--445) and his differentiability theorem for Lipschitz maps between Carnot groups (*Metriques de Carnot-Caratheodory et quasiisometries des espaces symetriques de rang un*,
Ann. of Math. 129 (1989), 1--60). Lemma 1 is close to results of X. Xie on model filiform groups (https://arxiv.org/abs/1308.3027); the proof here is self-contained apart from Pansu's theorem. The path argument in part 3 was found by `ga-qi-referee-2`. For Lemma 3 see C. M. Dafermos, *Continuous solutions for balance laws*, Ric. Mat. 55 (2006).
