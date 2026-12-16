---
rg: 2
id: bs12-explicit-matrix-below-the-twisted-laplacian
kind: claim
title: Explicit matrices below the twisted Laplacians show that BS(1,2) is not Frobenius stable
distinct_from:
  bs12-has-no-fd-h2-but-is-not-frobenius-stable: the same conclusion by the necessary condition; here the exact criterion is tested and the witness is written down.
  frobenius-stability-is-a-ground-state-trace-bound: that is the criterion; this is its first test on a group whose instability is not visible in the second cohomology of any finite-dimensional unitary representation.
---
**Setting.** `B = < a, t | t a t^(-1) = a^2 >`. Let `m >= 2`, `c_j = exp(2 pi i 2^j/(2^m - 1))`. On `C^(m+1)` with orthonormal basis `e_0, ..., e_(m-1), f` let

    a e_j = c_j e_j,  a f = f,      t e_j = e_(j-1) (j modulo m),  t f = f,
    u f = cos(h) f + sin(h) e_0,    u e_0 = cos(h) e_0 - sin(h) f,    u e_j = e_j otherwise,        h = 2^(-m).

Let `phi_m(a) = a` and `phi_m(t) = T = t u`. So `phi_m` is a true representation, turned a little in one plane. Let

    w  = e_(m-1) + sum_(0 <= j <= m-2) 2^(-j-1) e_j,          L = 1/(66 m),
    k1 = cos(h)(1 + a^*) w - T^* w,   k2 = sin(h)(conj(c_(m-1)) + a^*) w,   k3 = (a^(*2) - 1) w,
    M  = (L/2) sin(h) |1 - c_0| ( |e_(m-1)><w| + |w><e_(m-1)| ) - (L^2/2) sum_i |k_i><k_i|.

The matrix `M` depends on `m`; there is one for each `m`. The letter `t` is used for the generator and for the first matrix above; `phi_m(t)` is `T = t u`.

**Statement.** `M^t (x) 1 <= Delta_(phi_m)` in `M_(m+1) (x) C*(B)`, where `Delta` and `E` are as in `frobenius-stability-is-a-ground-state-trace-bound`. Moreover

    E(phi_m) >= tr M >= 0.03 * 4^(-m)/m,       def(phi_m)^2 <= 141 * 16^(-m).

So `E(phi_m)/def(phi_m)^2` is at least `2 * 10^(-4) * 4^m/m`. It is not bounded, and `B` is not Frobenius stable.

**The picture.** `w` is a slow wave: its size halves from step to step along the orbit of a point under doubling. The representation has `m` states on
this orbit and one state at rest at 1. Near 1 the two are hard to tell apart, so the turn `u` costs almost nothing. Roughly, to undo it one has to change all `m` steps.

**Limits.** The constants are not optimized. That `B` is not Frobenius stable was known here before.
