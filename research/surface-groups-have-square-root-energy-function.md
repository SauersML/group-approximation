---
rg: 2
id: surface-groups-have-square-root-energy-function
kind: claim
title: The energy function of a surface group has the order of a square root, and a small phase t as mistake costs about tan(pi/(4g)) |t| per dimension in genus g
distinct_from:
  energy-functions-of-z2-and-bs12: that defines the energy function and finds its order for Z^2 and BS(1,2); this treats surface groups of every genus and finds the constant for scalar mistakes.
  frobenius-stability-is-a-ground-state-trace-bound: that defines the energy of one almost representation and characterizes stability; this computes the energy for one family of groups.
---
**Setting.** Let `g >= 1` and `Gamma_g = <a_1, b_1, ..., a_g, b_g | [a_1,b_1] ... [a_g,b_g] = 1>`, with `[a,b] = a b a^(-1) b^(-1)`. Let `S` be the set of these `2g` generators. The energy `E(phi)` of a map `phi : S -> U(k)` is the smallest value of
`sum_s ||Psi(s) W - W phi(s)||_2^2` over unitary representations `Psi` of `Gamma_g` and isometries `W`. The energy function `e(x)` is the supremum of `E(phi)/k` over all `k` and all maps `phi` with `D(phi) = ||phi(r) - 1||_2^2 <= x k`, where `r` is the relator
(see `energy-functions-of-z2-and-bs12`). Put `t_g = tan(pi/(4g))`. So `t_1 = 1`, `t_2 = 0.414...`, `t_3 = 0.267...`, and `t_g` is about `pi/(4g)` for large `g`.

**Statement.**

1. *(Mistakes that are a phase.)* Let `phi : S -> U(k)` with `[phi(a_1),phi(b_1)] ... [phi(a_g),phi(b_g)] = exp(i theta) 1`, where `|theta| <= 1`. Then

       t_g |theta| - 5 |theta|^(3/2)  <=  E(phi)/k  <=  t_g |theta|.

   So to first order the energy depends only on the phase and the genus, and not on the matrices.
2. *(All mistakes.)* For `0 < x <= 1`,

       t_g x^(1/2) - 6 x^(3/4)  <=  e(x)  <=  x^(1/2) + 10 exp(-pi^2/x^(1/2)).

3. *(The group itself is not used.)* Let `g >= 2`. There is `delta_g > 0` such that `sum_s ||Psi(s) W - W phi(s)||_2^2 >= delta_g k` for all `k`, all `phi : S -> U(k)` and all isometries `W`, if `Psi` is a multiple of the regular representation of `Gamma_g`.

**Matrices.** For item 1 take the clock and shift matrices of size `k` for `a_1, b_1`, and `1` for the other generators. Then `theta = 2 pi/k`, and `|theta| <= 1` for `k >= 7`. To first order the best `Psi` is explicit too. Let `D(z)` be the displacement operators and `R(alpha)` the rotations of the harmonic oscillator, and let `gamma = pi + pi/g`. With
`zeta = exp(2 pi i/(4g))` and a length `l`, put

    V(a_m) = D(l zeta^(4m-4)) R(-gamma),      V(b_m) = D(exp(i gamma) l zeta^(4m-3)) R(gamma),      1 <= m <= g.

The relator is a scalar in these operators, and `Psi = phi (x) V` with `l^2 = t_g theta/(2g)`, for `theta > 0`. For `theta < 0` take the complex conjugates of the operators `V`. The isometry is `v -> v (x) (ground state)`.

**The picture, and how it differs from the plane.** Read the relator as a walk of `4g` steps. If the relator is a phase `theta` and the energy is small, then `theta` is, up to its sign and a smaller error, twice the area that the walk encloses, and the energy per dimension is half the sum of the squares of the steps. For the torus the best walk is a square.
For genus `g` it has `4g` sides, and the best shape is the regular `4g`-gon. For the same sum of the squares of the steps it encloses more area than a square. So a small phase of the same size costs less energy: in genus two about 41 percent of the cost for the torus. The law stays the same, the square root.

One could expect the hyperbolic plane here, since `Gamma_g` acts on it for `g >= 2`. But a weak magnetic field on the hyperbolic plane has no Landau levels: they begin at a positive field strength (A. Comtet), and even without a field the energies there stay above a positive bound. This is item 3 for the group.
The representations that are cheapest to first order come from a flat plane. The operators `V` above follow motions of the Euclidean plane: `a_m` acts as `z -> exp(-i gamma) z + l zeta^(4m-4)`, and `b_m` as `z -> exp(i gamma) (z + l zeta^(4m-3))`.
The beginnings of the relator move the point `0` once around the corners of a regular `4g`-gon, and its sides belong in turn to the letters `a_1, b_1, a_1^(-1), b_1^(-1), ...`. If the two sides of each generator are glued, all corners become one point. The angles of the polygon add up to `(4g-2) pi`, a multiple of `2 pi`, so going around this point is the identity.

**Limits.** For `g >= 2` the constants in item 2 differ by the factor `1/t_g`, about `4g/pi`. We expect `t_g` to be right for all mistakes, but we do not prove it. The representation `Psi` in the upper bounds is infinite-dimensional, so nothing follows about representations of size `k`.
All constants belong to the standard presentation.

**Related work.** That surface groups are not Frobenius stable is known (see `frobenius-stability-forces-degree-two-gap`). For permutations, N. Lazarovich, A. Levit and Y. Minsky, arXiv:1901.07182, prove that surface groups are flexibly stable. A. Dogon and T. Vidick, arXiv:2607.20135, note that their bound is linear and that Hilbert--Schmidt stability of surface groups is open. A. Comtet, *On the Landau levels on the hyperbolic plane*, Ann. Physics 173 (1987), 185 ff.
The inequality between the area of a closed polygon and the sum of the squares of its sides, with the regular polygon as the extreme case, is classical; see K.-K. Kwong, arXiv:2111.13352. We found neither the energy function of a surface group nor the constant `tan(pi/(4g))` in this setting in web searches on 2026-12-16.
