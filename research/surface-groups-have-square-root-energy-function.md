---
rg: 2
id: surface-groups-have-square-root-energy-function
kind: claim
title: The energy function of a surface group of genus g is tan(pi/(4g)) times the square root of x, up to an error of order x^(3/4)
distinct_from:
  energy-functions-of-z2-and-bs12: that defines the energy function and finds its order for Z^2 and BS(1,2); this treats surface groups of every genus and finds the constant.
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

       t_g x^(1/2) - 6 x^(3/4)  <=  e(x)  <=  t_g x^(1/2) + x^(3/4).

   So `e(x)/x^(1/2)` tends to `tan(pi/(4g))` as `x` tends to zero. Among all mistakes of the same size, those that are a phase cost the most, to first order.

3. *(Multiples of the regular representation do not help.)* Let `g >= 2`. There is `delta_g > 0` such that `sum_s ||Psi(s) W - W phi(s)||_2^2 >= delta_g k` for all `k`, all `phi : S -> U(k)` and all isometries `W`, if `Psi` is a multiple of the regular representation of `Gamma_g`.

**Matrices.** For item 1 take the clock and shift matrices of size `k` for `a_1, b_1`, and `1` for the other generators. Then `theta = 2 pi/k`, and `|theta| <= 1` for `k >= 7`. To first order the best `Psi` is explicit too. Let `D(z)` be the displacement operators and `R(alpha)` the rotations of the harmonic oscillator, and let `gamma = pi + pi/g`. With
`zeta = exp(2 pi i/(4g))` and a length `l`, put

    V(a_m) = D(l zeta^(4m-4)) R(-gamma),      V(b_m) = D(exp(i gamma) l zeta^(4m-3)) R(gamma),      1 <= m <= g.

The relator is a scalar in these operators, and `Psi = phi (x) V` with `l^2 = t_g theta/(2g)`, for `theta > 0`. For `theta < 0` take the complex conjugates of the operators `V`. The isometry is `v -> v (x) (ground state)`.

**From matrices to a polygon.** This is why, to first order, no `Psi` and no `W` do better than the regular polygon. Given `phi`, `Psi` and `W`, let `s` act on Hilbert--Schmidt operators by `X -> Psi(s) X phi(s)^*`, and take `xi = k^(-1/2) W`. Then `sum_s ||s xi - xi||^2` is the squared error of `Psi` and `W` per dimension, and the relator acts as `exp(-i theta)`. Let `xi` be a unit vector, and let the generators act by unitary operators for which the relator `x_1 ... x_n`, `n = 4g`, is the scalar `exp(i theta)`. Let `xi` walk along the relator: `p_j` is `x_1 ... x_j` applied to `xi`.

- *Sides.* Step `j` has length `||x_j xi - xi||`. A letter and its inverse give the same length. So the sum of the squares of all steps is exactly twice the energy `sum_s ||s xi - xi||^2` of the vector `xi`.
- *Area.* The walk ends at `exp(i theta) xi`. The sum of `Im <p_(j-1) - xi, p_j - xi>` over all steps is exactly `-sin(theta)`, because the terms `Im <p_(j-1), p_j>` cancel between a letter and its inverse, and the terms with `xi` telescope to `sin(theta)`. This sum is twice the area that the walk sweeps out as seen from `xi`, for the area form `Im < , >`.
- *Closing the walk.* The end differs from the start by at most `|theta|`, while we may assume that the steps have size at most `|theta|^(1/2)`, since otherwise the energy is already large enough. To close the polygon we change one corner. **This, and replacing `sin(theta)` by `theta`, are the only places where "to first order" enters.** The error is at most `5 |theta|^(3/2)`.
- *The inequality.* For closed polygons with `n` corners in any complex Hilbert space, twice the area is at most `cot(pi/n)/2` times the sum of the squares of the sides. The discrete Fourier transform proves this in two lines. The inequality is closely related to those of Fan, Taussky and Todd.

**Why the walk can be a regular polygon.** The relator uses each generator in both directions, `a, b, a^(-1), b^(-1), ...`. In the plane lattice the step `a^(-1)` is opposite to the step `a`, so four steps give at best a square, and one might think that `g` handles only give `g` squares. But the step of a letter is moved by all letters before it.
If the generators also turn the plane, the step `a^(-1)` need not be opposite to `a`. For the regular `4g`-gon the third side of each block of four is the first one turned by `pi/g`, so `b_m` has to turn the plane by `pi + pi/g`, and `a_m` by the opposite angle. In every block the turns cancel, so the whole relator does not turn the plane.
The operators `V` do exactly this.

**How it differs from the plane.** The law is the same, a square root. But the more handles, the cheaper the mistake: for the same sum of the squares of the steps, `4g` steps can enclose more area than four. In genus two a small mistake costs at most about 41 percent of what it can cost for the torus.

One could expect the hyperbolic plane here, since `Gamma_g` acts on it for `g >= 2`. But a weak magnetic field on the hyperbolic plane has no Landau levels: they begin at a positive field strength (A. Comtet), and even without a field the energies there stay above a positive bound. This is item 3 for the group.
The representations used here, which are cheapest to first order, come from a flat plane.

**A mistake that is not a phase.** Think of the mistake as a small magnetic flux through each cell of a surface. Cover the surface of genus `g` by a flat surface made of regular `4g`-gons that has a map to the plane which preserves lengths and angles except at the corners (for `g = 1` it is the plane itself). This is possible because the angles of the polygon add up to `(4g-2) pi`, a multiple of `2 pi`. Put the flux of each cell at a random point of the cell and push it out to
infinity, straight away from a chosen center in the plane. An edge is then disturbed once for each flux line that crosses it. On average this number is the area of the triangle between the center and the edge, divided by the area of a cell. This is the flux of a constant magnetic field through the triangle, measured in fluxes of one cell, as for a phase. The bound uses only how many factors are inserted along an edge, so the order of the matrices does not matter. The number is random, and its variance is at most its mean; this gives the error `x^(3/4)`.

**Limits.** The representation `Psi` in the upper bounds is infinite-dimensional, so nothing follows about representations of size `k`. The constant belongs to the standard presentation. The lower bounds say something only for small mistakes: `|theta| < t_g^2/25` in item 1 and `x < (t_g/6)^4` in item 2.

**Related work.** That surface groups are not Frobenius stable is known (see `frobenius-stability-forces-degree-two-gap`). For permutations, N. Lazarovich, A. Levit and Y. Minsky, arXiv:1901.07182, prove that surface groups are flexibly stable. A. Dogon and T. Vidick, arXiv:2607.20135, note that the bound of Lazarovich, Levit and Minsky is linear, and that Hilbert--Schmidt stability of surface groups is open. A. Comtet, *On the Landau levels on the hyperbolic plane*, Ann. Physics 173 (1987), 185--209.
The inequality between the area of a closed polygon and the sum of the squares of its sides, with the regular polygon as the extreme case, is classical; see K. Fan, O. Taussky and J. Todd, *Discrete analogs of inequalities of Wirtinger*, Monatsh. Math. 59 (1955), 73--90, for the inequality for periodic sequences behind it, and K.-K. Kwong, arXiv:2111.13352. We found neither the energy function of a surface group nor the constant `tan(pi/(4g))` in this setting in web searches on 2026-12-16.
