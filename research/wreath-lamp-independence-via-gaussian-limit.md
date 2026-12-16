---
rg: 2
id: wreath-lamp-independence-via-gaussian-limit
kind: route
title: One nontrivial lamp gives Gaussian lamps by a central limit, and the pair then admits every lamp
target: wreath-hyperlinearity-does-not-depend-on-the-lamp
requires:
  - wreath-products-of-hyperlinear-are-hyperlinear
  - binary-free-and-ordinary-coset-wreaths-share-hyperlinearity
---
Notation is as in `wreath-products-of-hyperlinear-via-thinned-lamps`; `X = H/K` and `o = K`.

**3 implies 2.** This is the general statement of the first premise.

**2 implies 1.** Take `A = Z/2`.

**1 implies 3.** Let `W = A wr_X H` be hyperlinear, let `a != 1` be in `A`, and let `N = L(W)`, which is embeddable. For `x` in `X` let `a_x` in `W` be the lamp `a` at the place `x`. Put `y_x = r (u_(a_x) + u_(a_x)*)`, where the number `r > 0`
is chosen with `tau(y_x^2) = 1`; so `r = 1/2` if `a^2 = 1`, and `r = 2^(-1/2)` if not. Then `y_x` is self-adjoint and bounded, `u_h y_x u_h* = y_(hx)`, `tau(y_x) = 0`, and `tau(y_x y_x') = 0` for `x != x'`, because lamps at different places are independent.

For a real number `c` and an integer `n >= 1`, let `v_n(x, c)` be the `n`-th tensor power of `exp(i c y_x / n^(1/2))`, a unitary in the `n`-th tensor power `N_n` of `N`, and let `u_(h,n)` be the `n`-th tensor power of `u_h`. Then `u_(h,n) v_n(x,c) u_(h,n)* = v_n(hx, c)`. Consider a word
`v_n(x_1, c_1) ... v_n(x_m, c_m) u_(h,n)`. Its trace is the `n`-th power of `T_n = tau( exp(i c_1 y_(x_1)/n^(1/2)) ... exp(i c_m y_(x_m)/n^(1/2)) u_h )`.

- If `h != 1`, then `T_n = tau(u_h) + O(n^(-1/2)) = O(n^(-1/2))`, so `T_n^n` tends to `0`.
- If `h = 1`, expand to second order. The terms of first order have trace zero, and
  `T_n = 1 - (1/2n) (sum over i of c_i^2 + 2 sum over i < j of c_i c_j tau(y_(x_i) y_(x_j))) + O(n^(-3/2)) = 1 - (1/2n) (sum over x of C_x^2) + O(n^(-3/2))`, where `C_x` is the sum of the `c_i` with `x_i = x`. So `T_n^n` tends to `exp(-(1/2) sum over x of C_x^2)`.

These limits are the traces of the words `exp(i c_1 g_(x_1)) ... exp(i c_m g_(x_m)) u_h` in the crossed product of `L^infinity(R^X, gamma^X)` by `H`, where the `g_x` are the coordinates, independent standard Gaussian variables. The unitaries `exp(i c g_x)` generate `L^infinity(R^X, gamma^X)`.
So this crossed product embeds, preserving the trace, in a tracial ultraproduct of the `N_n`, and it is embeddable. That is condition 3 of the second premise for the pair `K <= H`, and it is equivalent there to condition 5, the hyperlinearity of `H *_K (K x Z)`. QED
