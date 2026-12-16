---
rg: 2
id: op-squarepeg-limiting-angle
kind: claim
title: A Jordan curve with finitely many bad points, each approached at a limiting angle to the radius, contains a square
---
**Setting.** `J: R/Z -> R^2` is a Jordan curve and `F` a finite set of parameters such that

1. every parameter outside `F` has a neighbourhood on which `J` has finite length;
2. for `t0` in `F` and each of the two sides of `t0`, there is a one-sided neighbourhood of `t0` on which `J`, without the point `p = J(t0)`,
   is a `C^1` arc with non-zero velocity, and the angle in `[0, pi]` between the velocity and the vector `J(t) - p` has a limit as `t -> t0`.

So each arm of `J` at `p` may arrive along a tangent, along a spiral of any pitch, or winding ever more tightly round `p`, with finite or infinite length and
swept area. No relation between the two arms at `p` is assumed.

**Statement.** `J` contains the four corners of a square. More generally it inscribes a rectangle of every similarity class.

**Examples.** Curves that are `C^1` with non-zero velocity except for finitely many cusps, corners or spiral points, such as `r = theta^{-a}` with `a > 0`, `r = 1/log theta`, `r = e^{-c theta}` with `c > 0`; the radii may also oscillate, as long as
the angle to the radius has a limit.

**Relation to the literature (2026-12-15).** Both ingredients are known: curves of finite length (Asano and Ike, `op-squarepeg-liouville-regular`), and arms whose limiting angle is a right angle, which
contain rectangles themselves (`op-squarepeg-tight-coils`; see there for V. Jandhyala's unrefereed result). A theorem of the same kind, with one crossing of each small circle in place of
the limiting angle and with a bound for the turning, is Theorem 1.13 of V. Jandhyala, https://doi.org/10.5281/zenodo.25166552. We have not seen the statement above in print.

**Not covered.** Arms of infinite length whose angle to the radius has no limit (many of them are treated in `op-squarepeg-winding-arms`), and curves with infinitely many points that have no neighbourhood of finite length. (Arms of finite length need no limiting angle.)
