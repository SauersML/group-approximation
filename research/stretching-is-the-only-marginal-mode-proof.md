---
rg: 2
id: stretching-is-the-only-marginal-mode-proof
kind: route
title: "The generator acts triangularly on symmetric Laurent polynomials; the variation of the cross-ratio gives the stretching mode"
target: stretching-is-the-only-marginal-mode-of-the-four-arm-chain
requires: []
---

*16 December 2026. AI proof, read by one other AI agent, whose repairs are included. No human expert has read it.*

Write `c_ij = cot((t_i - t_j)/2)`, `c_i = sum_(j != i) c_ij`, `D_i` for the derivative in `t_i`.

## 1. The exponent 5/4

By locality each interface of percolation, seen through the radial conformal map, moves as `sqrt(6)` times a Brownian motion and is pushed by the growth of the others. Four of them growing at unit rate have the generator

    L_0 = 3 sum_i D_i^2 + sum_i c_i D_i,

up to the time when two angles meet, and the logarithm of the conformal radius falls at rate 4.

For three different indices `c_ij c_ik + c_ji c_jk + c_ki c_kj = -1`. (Put `A, B, C` for the three half differences, `A + B + C = 0`; then `cot A cot B + cot B cot C + cot C cot A = 1`.) There are 4 triples, and each is counted twice in `sum_i c_i^2`. So

    sum_i c_i^2 = K - 8,   K = sum over ordered pairs i != j of c_ij^2.

For `h = prod_(i<j) |sin((t_i-t_j)/2)|^(1/3)` we have `D_i log h = c_i / 6` and `D_i^2 log h = -(1/12) sum_(j != i) (1 + c_ij^2)`. Therefore

    L_0 h / h = 3 sum_i [ c_i^2/36 - (1/12) sum_j (1 + c_ij^2) ] + (1/6) sum_i c_i^2
              = (1/4)(K - 8) - (1/4)(12 + K) = -5.

The rate per unit of the logarithm of the radius is `5/4`. The Doob transform by `h` adds the drift `6 D_i log h = c_i`, so the new drift is `2 c_i`. This is (1). It is the process conditioned to survive: `h` is positive, vanishes when two angles meet, and is the lowest eigenfunction, because by Section 2 all rates of (1) other than that of the constants are positive.

The points never meet. Let `G = sum_(i<j) log |sin((t_i-t_j)/2)| <= 0` and let `L` be the generator of (1), that is `3 sum D_i^2 + 2 sum c_i D_i`. Then `D_i G = c_i/2` and

    L G = -(3/4)(12 + K) + sum_i c_i^2 = -(3/4)(12 + K) + K - 8 = K/4 - 17 >= -17.

So `-G(t_s) - 17 s`, stopped when `-G` reaches a level `M`, is a supermartingale, and `-G >= 0`. The probability that `-G` reaches `M` before time `s` is at most `(-G(t_0) + 17 s)/M`, which tends to 0 as `M` grows. Hence (1) has a solution for all times, also when several points come close together.

## 2. The eigenfunctions

The generator of (1) is `L = 3 sum_i D_i^2 + 2 sum_(i<j) c_ij (D_i - D_j)`. Let `E_i = z_i d/dz_i`. Then `D_i = i E_i` and `c_ij = i (z_i + z_j)/(z_i - z_j)` (here `i` in front is the imaginary unit), so `L = -3 H` with

    H = sum_i E_i^2 + (2/3) sum_(i<j) ((z_i + z_j)/(z_i - z_j)) (E_i - E_j).

**Symmetric Laurent polynomials.** For `a > b` with `n = a - b` an integer, the operator `((z_i+z_j)/(z_i-z_j)) (E_i - E_j)` sends `z_i^a z_j^b + z_i^b z_j^a` to

    n (z_i z_j)^b (z_i + z_j)(z_i^n - z_j^n)/(z_i - z_j)
      = n [ z_i^a z_j^b + z_i^b z_j^a + 2 sum_(0<k<n) z_i^(a-k) z_j^(b+k) ],

and it kills `(z_i z_j)^a`. So `H` maps the monomial symmetric function `m_l`, with `l_1 >= ... >= l_4` integers, to `e(l) m_l` plus a combination of `m_k` with `k` of the same degree and strictly smaller in the dominance order, where

    e(l) = sum_i l_i^2 + (2/3) sum_(i<j) (l_i - l_j)
         = sum_i l_i^2 + (2/3)(3 l_1 + l_2 - l_3 - 3 l_4).

The same computation holds for `exp(i(t_1+...+t_4)/2)` times a symmetric Laurent polynomial, which is a combination of monomials with exponents in `Z + 1/2`.

If `k < l` in the dominance order then `e(k) < e(l)`: both `sum l_i^2` and `3 l_1 + l_2 - l_3 - 3 l_4 = 2(l_1 + (l_1+l_2) + (l_1+l_2+l_3)) - 3 (l_1+...+l_4)` do not decrease, and the second increases strictly. Only finitely many `k` lie below a given `l`. So the triangular matrix can be diagonalized, and for each `l` there is an eigenfunction `f_l = m_l + lower terms` with `L f_l = -3 e(l) f_l`. It is homogeneous of degree `S = sum l_i`, which gives its behaviour under rotations. The rate per unit of the logarithm of the radius is `3 e(l)/4 = zeta(l)`.

**They describe the chain.** `f_l` and `L f_l` are bounded, and `f_l` is smooth, so by Ito's formula `f_l(t_s) exp(3 e(l) s)` is a martingale on bounded time intervals (the stochastic integral has bounded integrand; the points do not meet by Section 1). Hence `E[f_l(t_s)] = exp(-3 e(l) s) f_l(t_0)`.

**They are complete.** Let `T` be the shift of the indices by one, with `2 pi` added to the angle that passes. On `X` we have `T^2 = 1`, so each function is a sum of an even one (`g T = g`) and an odd one (`g T = -g`). An even function is a function of the unordered set `{z_1, ..., z_4}`. The function `exp(i sum t_i / 2)` is odd, because `T` adds `2 pi` to `sum t_i`. So an odd function is `exp(i sum t_i/2)` times an even one. By the theorem of Stone and Weierstrass symmetric Laurent polynomials are dense in the continuous functions of unordered quadruples on the circle. So the span of the `f_l` is dense in `L^2` of `X` with the weight `w = prod_(i<j) |sin((t_i-t_j)/2)|^(4/3)`, for which (1) is reversible, since `2 c_i = 3 D_i log w`. The operator `L` is symmetric on this span: in the integration by parts the boundary terms vanish, because `w` tends to 0 where two angles meet and the derivatives of the `f_l` are bounded. So different eigenvalues have orthogonal eigenfunctions, and the rates of a function are those of the modes it contains.

## 3. The list

Put `d(l) = sum_(i<j) (l_i - l_j) >= 0`, so `zeta(l) = (3/4)(sum l_i^2 + (2/3) d(l))`. If the `l_i` are not all equal, at least three of the six differences are at least 1, so `d(l) >= 3`.

*Integers.* All equal to `k`: `zeta = 3 k^2`, which is 0 or at least 3. Not all equal: `sum l_i^2 >= 1`. If it is 1, then `l` is `(1,0,0,0)` or `(0,0,0,-1)`, `d = 3`, `zeta = 9/4`, `S = 1` or `-1`. If it is at least 2, then `zeta >= (3/4)(2+2) = 3`.

*Half-integers.* All equal to `k`: `zeta = 3 k^2`, which is `3/4` for `k = 1/2` and `k = -1/2`, with `S = 2` and `-2`, and at least `27/4` otherwise. Not all equal: if all `|l_i| = 1/2`, then `sum l_i^2 = 1`. The cases are `(1/2,1/2,1/2,-1/2)` and `(1/2,-1/2,-1/2,-1/2)` with `d = 3`, `zeta = 9/4`, `S = 1` and `-1`, and `(1/2,1/2,-1/2,-1/2)` with `d = 4`, `zeta = 11/4`, `S = 0`. If some `|l_i| >= 3/2`, then `sum l_i^2 >= 3` and `zeta >= (3/4)(3+2) = 15/4`.

This is the list in item 3. A function that is invariant under rotation by `2 pi/m` contains only modes with `S` divisible by `m`. For `m >= 3` the modes with `S = 1, -1, 2, -2` are excluded, and every mode that is left, other than constants, has rate at least `11/4`.

*General `kappa`.* With `sqrt(kappa)` in place of `sqrt(6)` in (1) and `z = exp(i sum t_i/2)`, the drift terms cancel in `sum t_i`, so `sum t_i` is a Brownian motion with variance `4 kappa` per unit of time and `E z` decays like `exp(-kappa t/2)`, which is the rate `kappa/8` per unit of the logarithm of the radius. The exponent for four curves that meet in an inner point is `(64 - (kappa-4)^2)/(8 kappa)`. The sum is `(48 + 8 kappa)/(8 kappa) = 1 + 6/kappa`.

## 4. Stretching

Let `lambda = (z_1-z_2)(z_3-z_4) / ((z_1-z_3)(z_2-z_4))`. Then `1 - lambda = (z_4-z_1)(z_3-z_2)/((z_1-z_3)(z_2-z_4))`. Cardy's formula says `F = F(lambda)` with `F'(lambda) = C (lambda(1-lambda))^(-2/3)`, `C != 0` (its sign depends on which pair of arcs is connected).

Let `f` be the quasiconformal map of the sphere with coefficient `s mu`, normalized in any way, and `v` its derivative in `s` at 0. Up to a quadratic polynomial, which does not change cross-ratios, `v(z) = (1/pi) integral mu(w)/(z - w) dA(w)`. For the kernel `1/(z-w)` the relative change of `z_i - z_j` is `-1/((z_i-w)(z_j-w))`. Therefore the change of `log lambda` is

    - [ (z_1-w)(z_2-w) + (z_3-w)(z_4-w) - (z_1-w)(z_3-w) - (z_2-w)(z_4-w) ] / P(w)
      = - (z_4-z_1)(z_3-z_2) / P(w),      P(w) = prod_i (z_i - w),

because the terms with `w^2` and `w` cancel. So the change of `lambda` is `-lambda(1-lambda)(z_1-z_3)(z_2-z_4)/P(w)`, and the change of `F` is

    K(w) = - C (lambda(1-lambda))^(1/3) (z_1-z_3)(z_2-z_4) / P(w).

Its absolute value at `w = 0` is `|C|` times

    |z_12 z_34 z_14 z_23|^(1/3) |z_13 z_24|^(1 - 2/3) = prod_(i<j) |z_i - z_j|^(1/3) = 4 h(t),

since `|z_i - z_j| = 2 |sin((t_i-t_j)/2)|`. For the phase, `z_a - z_b = 2 i sin((t_a-t_b)/2) exp(i(t_a+t_b)/2)`, and `sin((t_1-t_3)/2)`, `sin((t_2-t_4)/2)` are both negative. So `(z_1-z_3)(z_2-z_4)` is a negative number times `exp(i sum t_i/2)`. Division by `P(0) = exp(i sum t_i)` gives `K(0) = 4 C h(t) exp(-i sum t_i/2)`.

A map of the disc is extended to the sphere by reflection. The reflected coefficient changes `lambda` by the complex conjugate amount: if `f` belongs to the coefficient inside the disc and `R` is the reflection, then `R f R` belongs to the reflected coefficient; `R` fixes the points `z_i` and turns the cross-ratio of any four points into its conjugate, so the cross-ratio of the points `R f R(z_i) = R f(z_i)` is the conjugate of that of the points `f(z_i)`. So the derivative of `F` is `(2/pi) integral Re(mu(w) K(w)) dA(w)`, which is item 4 with `c = 8C/pi`.

**An independent check.** Let the remaining domain have conformal radius `r` around the point. A coefficient `mu` at the point is seen in the disc with the factor `r^(-2)` for area, up to a phase that is 1 for the normalization used here. So the response to stretching is `r^(-2) h exp(-i sum t_i/2)`, and the probability to be pivotal behaves as `r^(-5/4) h`. A change of the law near the point does not influence the exploration before it comes there (locality). So the response, as a derivative of conditional crossing probabilities, must be a martingale of the process without the condition. With `r = exp(-4t)` this demands `L_0 g = -8 g` for `g = h exp(-i sum t_i/2)`. Sections 1 and 2 give, independently, `-5` from `h` and `-3` from the mode, together `-8`. The two computations agree.
