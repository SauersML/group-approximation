---
rg: 2
id: op-squarepeg-tight-coils
kind: claim
title: An arm that winds into a point ever more tangentially contains rectangles of every shape in every neighbourhood of the point
---
**Setting.** Let `g: [theta0, oo) -> (0, oo)` be `C^1` with

1. `g(theta) -> 0` and `g'(theta)/g(theta) -> 0` as `theta -> oo`;
2. `g(theta + 2 pi) < g(theta)` for all `theta`.

The *arm* is `z(theta) = sqrt(g(theta)) e^{i theta}`. It winds into `0`. By (1) the angle between the arm and the radius tends to `pi/2`, and
by (2) successive turns do not meet. The radius need not be monotone: inside one turn it may go up and down. The length of the arm and the area swept by its
radius may be finite or infinite.

**Statement.** Let `0 < tau < pi` and `Theta >= theta0`. There are four parameters `>= Theta` whose points on the arm are
the corners of a rectangle with angle `tau` between its diagonals. For `tau = pi/2` this is a square.

So a Jordan curve that contains such an arm, together with its end point `0`, inscribes infinitely many rectangles of every similarity class, in every
neighbourhood of the end point. If the swept area is infinite, as for `g = 1/theta`, such a curve is outside the class of Liouville regular curves (`op-squarepeg-liouville-regular`).

**Relation to the literature (checked 2026-12-15).** The statement is not new. It follows from Corollary 1.11 of V. Jandhyala, *Inscribed rectangles at the quadratic
variation threshold and on distorted spirals*, https://doi.org/10.5281/zenodo.25166552, version 2 (13 December 2026, not refereed), used with the monotone radius
`sup_{s >= theta} sqrt(g(s))`; that result also allows a bi-Lipschitz distortion of the plane. For squares and `g' < 0` a similar statement, with a similar method (an alternating sum of
areas that is monotone and tends to `0`), is Theorem 11 of
O. Paloviita, *Inscribed squares on monotone spirals*, https://doi.org/10.5281/zenodo.24790568, version 2 (3 December 2026, not refereed). What is given here is a short self-contained proof
for all rectangles, with a referee report.
