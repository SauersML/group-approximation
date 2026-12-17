---
rg: 2
id: stretching-is-the-only-marginal-mode-of-the-four-arm-chain
kind: claim
title: "Among the modes of the four interface angles at a pivotal point of CLE(6), only density and stretching have exponent at most 2"
---

**In plain words.** At a pivotal point of critical percolation four interfaces meet. Follow them inwards from far away. How fast do they forget where they started? The answer is a list of numbers. The list starts with the constant mode, which belongs to changing the density of black. Next comes stretching the plane, and it sits exactly on the border between changes that are expected to matter from far away and changes that are not. All others lie beyond the border.

**Setting.** Four points `z_i = exp(i t_i)` on the unit circle, `t_1 < t_2 < t_3 < t_4 < t_1 + 2 pi`, move by

    dt_i = sqrt(6) dB_i + 2 sum_(j != i) cot((t_i - t_j)/2) dt.                (1)

These are the tips of four percolation interfaces that grow together towards 0, seen through the conformal map of the remaining domain to the disc, under the condition that no two of the four angles ever meet. The conformal radius of the remaining domain is `exp(-4t)`. The regions between the interfaces are black, white, black, white, so configurations are taken up to the shift of the indices by two (with `2 pi` added to the angles that pass). Let `X` be the space of these configurations. (This matters: if the four interfaces carried names, the function `exp(i(t_1+...+t_4)/4)` would be allowed, with the smaller rate `3/16`.) *Rates* are per unit of the logarithm of the conformal radius.

**Statement.**

1. Without the condition the drift in (1) is `sum cot`, with factor 1, and the process stops when two angles meet. For that process `h = prod_(i<j) |sin((t_i - t_j)/2)|^(1/3)` is an eigenfunction with rate `5/4`, and (1) is its Doob transform.
2. Let `w = prod_(i<j) |sin((t_i-t_j)/2)|^(4/3)`. The space `L^2(X, w)` has a complete system of eigenfunctions `f_l` for (1), one for each `l_1 >= l_2 >= l_3 >= l_4` with all `l_i` integers or all `l_i` in `Z + 1/2`. The rate is

        zeta(l) = (3/4) [ l_1^2 + l_2^2 + l_3^2 + l_4^2 + (2/3)(3 l_1 + l_2 - l_3 - 3 l_4) ],

    and `f_l` is multiplied by `exp(i S a)` under a rotation by the angle `a`, where `S = l_1 + l_2 + l_3 + l_4`.
3. The rates up to `11/4` are: `0` for constants; `3/4` for `exp(i(t_1+t_2+t_3+t_4)/2)` and its conjugate, with `S = 2` and `-2`; `9/4`, with `S = 1` or `-1`; `11/4`, with `S = 0`. So a function that is invariant under rotation by `2 pi / m`, with `m >= 3`, and has mean 0 for the stationary law, decays at rate at least `11/4`.
4. The mode with rate `3/4` is stretching. Let `F` be Cardy's crossing probability of the disc with the marked points `z_1, ..., z_4`, and deform the disc by a quasiconformal map with small Beltrami coefficient `mu` supported near 0. Then the derivative of `F` is

        integral of Re( mu(w) G(w) ) dA(w),   G(0) = c * h(t) * exp(-i (t_1+t_2+t_3+t_4)/2),

    with a constant `c != 0`.

**What it means (heuristic, not part of the statement).** The number `5/4 + zeta` plays the role of a scaling exponent for a local change at a pivotal point; a change made everywhere in the plane matters from far away if the exponent is below 2. Changing the density has exponent `5/4`. Stretching has exponent `5/4 + 3/4 = 2`, as it must, because it is a change of coordinates. Item 4 finds the same mode from Cardy's formula alone. A lattice with a rotation symmetry of order 3 or more forbids `S = 2`. For the same chain with a general parameter `kappa` the exponent of `exp(i sum t_i / 2)` is `1 + 6/kappa`, which equals 2 only for `kappa = 6`.

**What it does not say.** It describes the four angles only. A function of the whole shape of the remaining domain has further rates. It is a statement about the limit CLE(6), not about lattices.

**Credit.** Dyson's circular ensembles for several SLE curves, and the link between bulk exponents and the spectrum of the Calogero-Sutherland operator: Cardy, *Stochastic Loewner evolution and Dyson's circular ensembles*, J. Phys. A 36 (2003), L379, [arXiv:math-ph/0301039](https://arxiv.org/abs/math-ph/0301039) (the process without the condition; the value for (1) is in the erratum), and a second paper of 2004 in Phys. Lett. B 582, [arXiv:hep-th/0310291](https://arxiv.org/abs/hep-th/0310291). According to its abstract the second paper gets the weights of all bulk fields that couple to several boundary fields from this spectrum, so the stretching mode may already be contained there; only the abstract was read. The process (1) also in Healey and Lawler, [arXiv:2002.04128](https://arxiv.org/abs/2002.04128). The eigenfunctions are Jack polynomials; their eigenvalues are classical (Sutherland, Stanley, Macdonald). Cardy's formula: Smirnov 2001 for the triangular lattice. Locality: Lawler, Schramm and Werner. The exponent `5/4`: Smirnov and Werner 2001. The loop ensemble as the limit: Camia and Newman. The list in item 3 is a direct reading of this known spectrum. The comparison with Cardy's formula in item 4 was worked out here; two web searches did not find it elsewhere.

Used for: `critical-planar-percolation-has-one-scaling-limit`.
