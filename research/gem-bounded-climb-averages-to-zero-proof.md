---
rg: 2
id: gem-bounded-climb-averages-to-zero-proof
kind: route
title: Cut every step of the height to a bounded interval, so that the clipped climb of a product of commutators averages to exactly 0
target: gem-bounded-climb-averages-to-zero
requires: []
---
Notation as in the statement. For `s` in `S` let `c(s, x)` be `h(sx) - h(x)` cut off to the interval `[-C, C]`, and let `c(s^-1, x) = -c(s, s^-1 x)`,
which is `h(s^-1 x) - h(x)` cut off in the same way.

1. **The average is 0.** Let `a(u)` be the average of `c(u, x)` over `x` in `V`. Then `a(s^-1) = -a(s)`. Let `x_0 = x` and `x_j = u_j x_(j-1)`, and call
   `c(u_1, x_0) + ... + c(u_m, x_(m-1))` the clipped climb at `x`. When `x` runs once through `V`, so does each `x_(j-1)`. So the average of the
   clipped climb is `a(u_1) + ... + a(u_m)`, and this is 0, since every `s` occurs as often as `s^-1`.
2. **The bad share.** Let `B` be the share of the points `x` at which some step is cut off or condition 2 fails. Each of the `m` steps is cut off for
   a share at most `e` of the points `x`, so `B <= (m + 1) e`.
3. **The end.** At the other points the clipped climb is `h(wx) - h(x) >= 1`. At the bad points it is at least `-mC`. So `0 >= (1 - B) - B mC`, that is
   `B (1 + mC) >= 1`. Hence `(m + 1)(1 + mC) e >= 1`.
