---
rg: 2
id: long-periods-on-s3-need-large-stretching-proof
kind: route
title: "Take the section that is horizontal along all rays from a centre; bounded curvature keeps it nearly horizontal, but the Euler number makes it wind once around the fibre"
target: long-periods-on-s3-need-large-stretching
requires: []
---

Notation as in the claim. `H = ker t` is a connection on the circle bundle, invariant or not, and by the bound on the lifts horizontal lifts of curves exist.

## Theorem A

Let `s` be the section over `B` minus the south pole that is horizontal along all meridians, starting at one point over the north pole. Let `r` be the distance from the north pole, `f` the angle, and `k = s*t`. Then `k(d/dr) = 0`. Let `e_r`, `e_f` be the horizontal lifts of `d/dr`, `d/df`, and `k_f = k(d/df)`. As `s_*(d/dr) = e_r` and `s_*(d/df) = e_f + k_f X`, the derivative of `k_f` along the meridian is

    dt(e_r, e_f) + k_f dt(e_r, X).

So `|k_f'| <= L C^2 |d/df| + 2LC |k_f|`, and `k_f = 0` at the north pole. Hence the integral of `|k_f|` over the circle at distance `r` is at most `L C^2 exp(2LCr)` times the area inside.

Near the south pole the bundle is trivial, `t = dz + A` with `A` bounded and `z` of period `P`. The section winds once around the fibre there, because the Euler number is 1 or -1. So the integral of `k` over a small circle around the south pole is `P` or `-P`, up to an error that goes to 0 with the circle. The area inside is at most 1, and `r` is at most half the length of a great circle, which is `π^(1/2)/2 < 1`. So `P <= L C^2 exp(2LC)`. This is Theorem A. QED

## Theorem B

Over `D` use `X = d/dz` with `z` real, and `t = dz + A_z`, where `A_z` is a 1-form on `D` for each `z`. Then `dA_z/dz` is given by `dt(X, .)` on horizontal lifts, so `|dA_z/dz| <= 2LC`. The flow for the time `T'` preserves `t`, so `A_z` has period `T'` in `z`, and two values of `A_z` differ by at most `L C T'`.

Let `s` be the section over `D` that is horizontal along all rays from the centre, also written as a function `s` on `D`, and `k = s*t = ds + A_s`. Let `u` be the projection of `c`. Along `c` we have `dz = 1 - A_z(u')`, and along `s` below it `ds = k(u') - A_s(u')`. The curve `c` closes up over `D`, so the difference `z - s` returns to its value, and

    y  =  int k(u')  +  int (A_z - A_s)(u').

The first term is at most `L C^2 a exp(2LCd)`: this is the estimate from Theorem A, integrated along each ray up to the edge of `D`. The second is at most `L C T' q`. QED
