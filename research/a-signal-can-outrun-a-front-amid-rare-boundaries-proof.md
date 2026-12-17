---
rg: 2
id: a-signal-can-outrun-a-front-amid-rare-boundaries-proof
kind: route
title: "Particles follow Pascal's triangle mod 2; in its full rows every runner hands its value to the next one"
target: a-signal-can-outrun-a-front-amid-rare-boundaries
requires: []
---

Notation and parts 1 to 3 as in `a-signal-can-outrun-a-front-amid-rare-boundaries`.

**Part 1.** For a particle born at `(x,t)` look at `x - t`. It is the same for its right child, born at `(x+2, t+2)`, and smaller by 2 for its left child, born at `(x-1, t+1)`. A runner on its way stays to the left of `t + const` as well, since it moves from `(x-1, t+1)` to `(x+2, t+2)`. Values are handed over only at places where a child arrives or would arrive. So no influence gets to the right of `t + const`.

**Part 2.** Without cancellation, a particle of generation `k` with `m` steps to the right is born at `(-(k-m) + 2m, (k-m) + 2m) = (-k+3m, k+m)`. Different pairs `(k,m)` give different points. The point of `(k,m)` can be reached only from `(k-1,m)` by a step to the left and from `(k-1,m-1)` by a step to the right. As two children at the same point vanish, a particle is born there if and only if exactly one of these two exists. This is the rule of Pascal's triangle mod 2, so the births are the points with `binom(k,m)` odd. A birth up to time `T` has `k ≤ T`, and the first `T+1` rows of the triangle have at most `const · T^{log 3/log 2}` odd entries. The cone `-t ≤ x ≤ t` has area of order `T²` up to time `T`, and each particle is within distance `H` of at most `const · H²` points.

The right edge is `m = k`, the points `(2k, 2k)`; so it moves with speed 1.

**Part 3.** Let `k = 2^n`. All `binom(k-1,m)` with `0 ≤ m ≤ k-1` are odd, so the particles `P_0, ..., P_{k-1}` of generation `k-1` all exist, with `P_m` born at `(-(k-1)+3m, (k-1)+m)`. For `m = 1, ..., k-1` the left child of `P_m` and the right child of `P_{m-1}` arrive at the same point, `(-k+3m, k+m)`, and vanish. At this moment the runner of `P_m` starts there, so `c(P_m) = c(P_{m-1})`. No runner arrives at the place where the left child of `P_0` arrives, so `c(P_0)` is the label of `P_0`. Hence `c(P_{k-1})` is the label of `P_0`. The right child of `P_{k-1}` arrives at `(2k, 2k)`. No left child arrives there, since the particle that would send it, `(k-1,k)`, does not exist. So it is born, and its label is `c(P_{k-1})`, the label of `P_0`.

`P_0` is born at `(-(k-1), k-1)`. The distance is `2k + k - 1 = 3·2^n - 1`, and the time is `2k - (k-1) = 2^n + 1`. Labels have no effect on where particles are, so changing the label of `P_0` changes nothing else that is used here. ∎
