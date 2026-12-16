---
rg: 2
id: op-squarepeg-infinite-coils
kind: claim
title: A coil of infinite length with bounded, uniformly continuous slope contains small rectangles of every shape
---
**Setting.** Let `R: [theta0, oo) -> (0, oo)` be `C^1` with

1. `R(theta) -> 0` as `theta -> oo`, and `R(theta + 2 pi) < R(theta)` for all `theta`;
2. the slope `p = R'/R` is bounded and uniformly continuous on `[theta0, oo)`.

The *coil* is `z(theta) = R(theta) e^{i theta}`. It winds into `0`, and by (1) successive turns do not meet. By (2) it keeps an angle to the radius that is bounded away from
`0` and `pi` and changes at a controlled rate, but this angle need not have a limit. The turns may look like any curve `r = k(theta)` with `k > 0` of class `C^1` and period `2 pi`, and the shape may change on the way in. The radius need not be monotone.

**Statement.** If the coil has infinite length, then for every `0 < tau < pi` and every `Theta >= theta0` there are four parameters `>= Theta` whose points on the coil are the corners of a rectangle with angle
`tau` between its diagonals. For `tau = pi/2` this is a square.

More precisely, let `T(theta) = (1/2) int_theta^{theta + 2 pi} R^2` be the area swept in one turn. The conclusion holds unless there are an integer `L >= 1` and a number `q < 1` with
`T(theta + 2 pi L) <= q T(theta)` for all large `theta`, and in that case the coil has finite length.

**Examples.** Let `R(theta) = rho(theta) k(theta)` with `k > 0` of class `C^1` and period `2 pi`, and `rho` of class `C^1`, strictly decreasing to `0`. The shape `k` is arbitrary; it may have a
fourfold symmetry, as `k = 1 + cos(4 theta)/20`, where every late turn is close to a curve with a whole family of squares.

1. `rho'/rho -> 0`, for instance `theta^{-a}` with `a > 0`, `1/log theta`, `e^{-sqrt theta}`. Then `T(theta + 2 pi L)/T(theta) -> 1` for every `L`, so the conclusion holds, also when the length is finite. This case was known, see below.
2. `log rho` has slope `-1/(2 theta)`, except that during the turns number `2^(2^n)` it falls by a fixed amount, however large, each time with the same smooth profile. The turns do not close up, but for every `L` there are late groups of `L` turns that are nearly equal, so the conclusion holds. This coil has infinite length.

If `p -> 0`, the statement contains `op-squarepeg-tight-coils`.

**Relation to the literature (2026-12-16).** V. Jandhyala, *Inscribed rectangles at the quadratic variation threshold and on distorted spirals*, https://doi.org/10.5281/zenodo.25166552, version 2 (not refereed), has results that overlap with this one. His Theorem 1.5 gives rectangles of every shape on every coil with
nonincreasing radius that is not bounded by `C e^{-c theta}`, without any condition on the slope; so for monotone `R` the first sentence of the Statement is his. His Corollary 1.11 allows a bi-Lipschitz distortion of the plane if the ratio of successive radii tends to `1`; this includes example 1, with every shape `k`, the fourfold ones too. His Theorem 1.10 allows ratios
that stay close to `1`, or distortions that become nearly round. For squares and coils of infinite swept area, a small ripple of the radius is allowed in Theorem 54 of O. Paloviita, *Inscribed squares on monotone spirals*, https://doi.org/10.5281/zenodo.24790568, version 2 (`R^2` may rise again by at most a tenth, with a condition on the envelope), and in Corollary 11 of the
research notes *Inscribed squares at a spiral point* by zzstoatzz, 10 October 2026, cited by Jandhyala (`R^2` may rise again by at most a fiftieth); neither is refereed. Paloviita (Section 8, question 5) lists as open, for coils `r = R(theta)`: a larger ripple, an envelope that falls faster, and shapes such as those with a fourfold symmetry. The statement above answers this for infinite length and slopes as in (2). What we have not seen in print is the case of a radius that goes up and down by a large factor in each turn, when the gaps between the turns do not close,
as in example 2 with large drops and a shape `k` far from constant, or when no bi-Lipschitz map straightens the turns, since gaps may be pinched at one angle and wide at another. The proof is different: it does not pass to a limit shape. C. Hugelmeyer, *Inscribed squares and relation avoiding paths*, arXiv:2301.01340, shows that a conjecture on paths
in complex vector spaces (his Spiral Conjecture) would give squares on all Jordan curves that are smooth away from finitely many points.

**Not covered.** Coils whose slope is unbounded or oscillates faster and faster, and arms that turn back round `0`.
