---
rg: 2
id: op-squarepeg-winding-arms-proof
kind: route
title: A controlled coil has finite length or contains rectangles of every shape
target: op-squarepeg-winding-arms
requires: [op-squarepeg-infinite-coils, op-squarepeg-liouville-regular]
---
Take a controlled coil at `P = J(t0)`, run towards `P`, and put `P = 0`. (Reversing the direction replaces `chi` by `pi - chi`.) Parametrise it by arc length `s` and write it as `R(s) e^{i phi(s)}`, `R > 0`, `R` and `phi` of class `C^1`. Then `R' = cos chi` and
`R |phi'| = sin chi >= sin delta > 0`. So `phi'` has no zero, and after a reflection of the plane, which does not change similarity classes of rectangles, `phi' > 0`. Use `theta = phi` as parameter. Then `p = d(log R)/d theta = cot chi` is bounded by `cot delta`. On `[delta, pi - delta]` the function `cot`
is Lipschitz, so `p` is uniformly continuous. As `R -> 0` at `P` and `p` is bounded, `theta -> oo` there.

The points with parameters `theta` and `theta + 2 pi` lie on the same ray from `0` and are distinct, so `R(theta + 2 pi) - R(theta)` has no zero and has a constant sign. If it were positive, `R(theta + 2 pi j)` would increase with `j`, but it tends to `0`. So `R(theta + 2 pi) < R(theta)`.

These are the hypotheses of `op-squarepeg-infinite-coils`. If some controlled coil at some point of `F` has infinite length, it contains the corners of a rectangle with every given angle between the diagonals, and we are done. Otherwise every parameter, in `F` or not, has a neighbourhood on which `J` has finite length. By compactness
`J` has finite length, and `op-squarepeg-liouville-regular`, items 1 and 2, gives a rectangle with every angle between the diagonals. QED.
