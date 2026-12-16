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

1. `rho'/rho -> 0`, for instance `theta^{-a}` with `a > 0`, `1/log theta`, `e^{-sqrt theta}`. Then `T(theta + 2 pi L)/T(theta) -> 1` for every `L`, so the conclusion holds, also when the length is finite. This case is contained in a preprint of V. Jandhyala, see below.
2. `log rho` has slope `-1/(2 theta)`, except that during the turns number `K^n`, `n = 1, 2, ...`, it falls by a further fixed amount `D`, however large, with the same smooth profile each time; `K >= 2` is an integer with `log K >= 2D`. The ratio of successive radii does not tend to `1`, but for every `L` there are late groups of `L` turns that are nearly
   equal, so the conclusion holds. This coil has infinite length.

The case `p -> 0` is `op-squarepeg-tight-coils`.

**Relation to the literature (2026-12-16).** Several unrefereed preprints overlap with this claim. V. Jandhyala, *Inscribed rectangles at the quadratic variation threshold and on distorted spirals*, https://doi.org/10.5281/zenodo.25166552, version 2: his Theorem 1.5 gives rectangles of every shape on every coil with nonincreasing radius that is not bounded by `C e^{-c theta}`,
without any condition on the slope; so for monotone `R` the first sentence of the Statement is his. For images of coils with nonincreasing radius under a bi-Lipschitz map of the plane, which need not have a monotone radius, he has the same if the ratio of successive radii tends to `1` (Corollary 1.11; this includes example 1 with every shape `k`), if it stays close to `1` or the distortion becomes nearly round
(Theorem 1.10), or if the radius, rescaled along some sequence of turns, has a continuous scaling limit (Theorem 1.6; elsewhere wide gaps may then stay open). O. Paloviita, *Inscribed squares on monotone spirals*, https://doi.org/10.5281/zenodo.24790568, version 2, has squares on coils with non-monotone radius: if late turns, rescaled, converge to a curve with a non-degenerate inscribed square (Theorem 17,
Corollary 55), or if `R^2` rises again by at most a tenth, its envelope does not fall too fast and the swept area is infinite (Theorem 54). Corollary 11 of the research notes *Inscribed squares at a spiral point* by zzstoatzz, 10 October 2026, is of the latter kind. Paloviita (Section 8, question 5) lists as open a larger ripple, an envelope that falls faster, and shapes all of whose squares are degenerate,
such as those with a fourfold symmetry; the statement above answers this for infinite length and slopes as in (2).

We have not seen the general statement in print. The results quoted do not seem to cover, for instance, squares in example 2 with large `D` and a shape `k` far from round all of whose squares are degenerate, or coils whose shape keeps changing so that two late turns nearly touch at one angle and are a fixed proportion apart at another. The proof is different: it does not pass to a limit shape.

C. Hugelmeyer, *Inscribed squares and relation avoiding paths*, arXiv:2301.01340, shows that a conjecture on paths
in complex vector spaces (his Spiral Conjecture) would give squares on all Jordan curves that are smooth away from finitely many points.

**Not covered.** Coils whose slope is unbounded or oscillates faster and faster, and arms that turn back round `0`.
