---
rg: 2
id: energy-functions-of-z2-and-bs12
kind: claim
title: The energy function of a group, and its size for Z^2 (square root) and BS(1,2) (inverse square of a logarithm)
distinct_from:
  frobenius-stability-is-a-ground-state-trace-bound: that defines the energy of one almost representation and characterizes stability; this takes the largest energy per dimension at a given defect and computes its size for two groups.
  bs12-explicit-matrix-below-the-twisted-laplacian: that is a witness for small turns; here large turns give the sharp order.
---
**Definition.** Let `Gamma = <S | R>` be finitely presented. For `phi : S -> U(k)` let `E(phi)` be as in `frobenius-stability-is-a-ground-state-trace-bound`: the smallest value of
`sum_s ||Psi(s) W - W phi(s)||_2^2` over unitary representations `Psi` and isometries `W`. Let `D(phi) = sum_(r in R) ||phi(r) - 1||_2^2`. The **energy function** of `Gamma` is

    e(x) = sup { E(phi)/k :  k >= 1, phi : S -> U(k), D(phi) <= x k },      x > 0.

So `x` is the squared defect per dimension, summed over the relators, and `e(x)` is the squared error per dimension, summed over the generators, that remains after the best choice of a true representation, possibly larger, and of a
subspace of it.

**Statement.**

1. `e` is nondecreasing and concave. Another finite presentation gives a function `e'` with `e'(x) <= C e(C x) + C x`.
2. If `e(x) <= C x` for all small `x`, then `Gamma` is Frobenius stable. Finite groups satisfy `e(x) <= C x`. For free groups `e = 0`, with the presentation without relators.
3. For `Z^2` there are `c, C > 0` with `c x^(1/2) <= e(x) <= C x^(1/2)` for small `x`.
4. For `BS(1,2)` there are `c, C > 0` with `c/log(1/x)^2 <= e(x) <= C/log(1/x)^2` for small `x`.
5. So `BS(1,2)` has no polynomial rate of stability in the normalized norm `k^(-1/2) ||y||_2`: for all small `d` there are unitary matrices `a, t` of some size `k` with `||t a t^(-1) - a^2|| <= d` in this norm, at distance at
   least `c/log(1/d)` from every pair of unitary matrices of size `k` that satisfies the relation.

**What it shows.** A small defect `x` can hide an error of order `x^(1/2)` in `Z^2`, and an error of order `1/log(1/x)^2` in `BS(1,2)`, which is far larger. For `Z^2` the reason is the lowest level of a
charged particle in a weak magnetic field. For `BS(1,2)` it is a wave that has to be at two scales at once.

**Limits.** The upper bounds use a standard averaging argument for amenable groups. They allow representations larger than `phi`, so they say nothing about representations of the same size. The lower bounds hold for both. The error in `Psi(s) W = W phi(s)` is not the distance
from `phi` to the compression `W^* Psi W`, which can be much smaller. We do not know whether Frobenius stability implies `e(x) <= C x`.

**Related work.** O. Becker and J. Mosheiff, arXiv:1811.00578, define a rate of stability for permutations with the same kind of invariance, and show that abelian groups have a polynomial rate. For the normalized Hilbert--Schmidt norm see A. Dogon, A. Levit and I. Vigdorovich,
arXiv:2407.11608, A. Dogon and T. Vidick, arXiv:2607.20135 (polynomial bounds for the lamplighter group), and M. Bansil and I. Kachkovskiy, arXiv:2608.31000 (two almost commuting self-adjoint matrices). M. Gerhold and O. Shalit, arXiv:1902.10362, find the best dilation of
`q`-commuting unitaries to multiples of commuting ones. We found neither the function `e` nor a rate for `BS(1,2)` in web searches on 2026-12-16.
