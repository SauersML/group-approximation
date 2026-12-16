---
rg: 2
id: op-squarepeg-limiting-angle-proof
kind: route
title: An arm with a limiting angle has finite length or contains rectangles of every shape
target: op-squarepeg-limiting-angle
requires: [op-squarepeg-tight-coils, op-squarepeg-liouville-regular]
---
Let `p = J(t0)`, `t0` in `F`, and take one arm at `p`, run towards `p`. Put `p = 0` and write the arm, parametrised by arc length `s`, as `r(s) e^{i phi(s)}` with `r > 0` and `phi` of class `C^1`.
Let `chi` be the angle between the velocity and the vector `J - p`; `chi -> chi_0`. (Reversing the direction of the arm replaces `chi` by `pi - chi`.) Then `r' = cos chi` and `r |phi'| = sin chi`.

**Case `chi_0 != pi/2`.** `r'` tends to `cos chi_0 != 0`. As `r > 0` and `r -> 0`, `cos chi_0 < 0`, and `r' <= -|cos chi_0|/2` near `p`. So the length of the arm near `p` is at most `2 r/|cos chi_0|`, which is finite.

**Case `chi_0 = pi/2`.** Near `p`, `sin chi > 0`, so `phi'` has no zero. Reflect the plane if necessary, so that `phi' > 0`. Now `d(log r)/d phi = cot chi -> 0`
and `log r -> -oo`, so `phi -> oo` at `p`. Use `theta = phi` as parameter and let `g(theta) = r^2`. Then `g` is `C^1` and positive, `g -> 0`, and `g'/g = 2 cot chi -> 0`. The points with parameters `theta` and
`theta + 2 pi` lie on the same ray from `p` and are distinct, so `g(theta + 2 pi) - g(theta)` has no zero and has a constant sign. If it were positive, `g(theta + 2 pi k)` would increase with `k`, but it tends to `0`. So
`g(theta + 2 pi) < g(theta)`. These are the hypotheses of `op-squarepeg-tight-coils`. So the arm contains the corners of a rectangle with any given angle between the diagonals, that is, of
every similarity class (a reflection of the plane does not change the similarity class of a rectangle), and in particular of a square.

**Conclusion.** If the second case occurs for some arm at some point of `F`, we are done. Otherwise every parameter, in `F` or not, has a neighbourhood on which `J` has finite length. By compactness `J` has finite length, and
`op-squarepeg-liouville-regular`, items 1 and 2, gives a rectangle with every angle between the diagonals. QED.
