---
rg: 2
id: torsion-free-nonrf-from-direct-finiteness-failure
kind: route
title: "A torsion-free hyperbolic group whose group algebra has a one-sided inverse is not residually finite"
target: torsion-free-non-residually-finite-hyperbolic-group
requires:
  - direct-finiteness-fails-in-every-positive-char
---

The torsion-free word-hyperbolic group `G_p` of `direct-finiteness-fails-in-every-positive-char` has `a, b` in `F_p[G_p]` with `ab = 1` and `ba != 1`. If `G_p` were residually finite, some finite quotient `Q` would separate the finitely many elements
of `G_p` in the support of `ba - 1`. Then the images of `a` and `b` in the finite-dimensional algebra `F_p[Q]` would satisfy `ab = 1` and `ba != 1`, which is impossible. So `G_p` is not residually finite.
