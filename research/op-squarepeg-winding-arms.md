---
rg: 2
id: op-squarepeg-winding-arms
kind: claim
title: A Jordan curve of finite length away from finitely many points, with controlled coils at these points, contains a square
---
**Setting.** `J: R/Z -> R^2` is a Jordan curve and `F` a finite set of parameters such that

1. every parameter outside `F` has a neighbourhood on which `J` has finite length;
2. for `t0` in `F` and each of the two sides of `t0`, there is a one-sided neighbourhood of `t0` on which `J` has finite length, or on which `J`, without the point `P = J(t0)`, is a *controlled coil*: a `C^1` arc with non-zero velocity for which the
   angle `chi` in `(0, pi)` between the velocity and the vector `J(t) - P` stays in `[delta, pi - delta]` for some `delta > 0`, and is a uniformly continuous function of a continuous branch of the polar angle about `P` along the arc.

The angle `chi` need not have a limit. No relation between the two arms at `P` is assumed.

**Statement.** `J` contains the four corners of a square. More generally it inscribes a rectangle of every similarity class.

**What it adds.** `op-squarepeg-limiting-angle` is the case in which `chi` has a limit: then the arm has finite length or `chi -> pi/2`. Here the late turns of a coil may look like any curve given in polar coordinates about `P` by a positive `C^1` function of the angle, one with a fourfold symmetry for instance, and their shape may go on changing.

**Relation to the literature (2026-12-16).** For arms of finite length this is the theorem of Asano and Ike, `op-squarepeg-liouville-regular`; their criterion also covers arms of infinite length that are `C^1` away from `P` and sweep a finite area, such as `r = theta^{-a}` with `1/2 < a <= 1` (arXiv:2609.11598, Theorem 6.3). For arms that cross every small circle about `P` once it overlaps with Theorem 1.13 of V. Jandhyala, https://doi.org/10.5281/zenodo.25166552 (not refereed), which assumes a bound for the turning but allows the winding
to reverse. Here the distance to `P` may go up and down within each turn. See `op-squarepeg-infinite-coils` for what was known about single coils.

**Not covered.** Arms of infinite length that come arbitrarily close to the radial direction, turn back round `P`, have infinitely many corners, or change direction faster and faster in terms of the polar angle; and curves with infinitely many points that have no neighbourhood of finite length.
