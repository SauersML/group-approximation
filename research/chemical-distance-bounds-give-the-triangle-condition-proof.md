---
rg: 2
id: chemical-distance-bounds-give-the-triangle-condition-proof
kind: route
title: "Split the triangle by the longest of its three sides; the other two sides are then short, and short sides are counted by the growth of the cluster"
target: chemical-distance-bounds-give-the-triangle-condition
requires: []
---

Let `u_n(x) = P(d(0,x) < n) = Σ_(k < n) s_k(x)`, so `Σ_x u_n(x) = M_n`, and let `*` be convolution on `Z^d`. By translation invariance and symmetry, `P(x <-> y) = Σ_n s_n(y - x)`, and the triangle sum is `T = (τ*τ*τ)(0)` with `τ = Σ_n s_n`. For functions `f, g, h ≥ 0` on `Z^d`

    (1)   (f*g*h)(0)  ≤  max f · Σ g · Σ h.

## Part 1

Write `T` as the sum over `i, j, k` of `(s_i * s_j * s_k)(0)`. In each term let `n` be the largest of the three indices. The other two are at most `n`, and `Σ_(k ≤ n) s_k = u_(n+1)`. There are three places for the largest index, so

    T  ≤  3 Σ_n (s_n * u_(n+1) * u_(n+1))(0)  ≤  3 Σ_n max_x s_n(x) · M_(n+1)^2,

by (1). QED

This uses neither independence nor the critical point.

## Part 2

Put `v_n = u_(2n) - u_n`, so `v_n(x) = P(n ≤ d(0,x) < 2n)`. Reveal all edges that touch a point at distance less than `n` from 0. If `n ≤ d(0,x) < 2n`, a shortest path from 0 to `x` passes a point `y` with `d(0,y) = n`. From there on it stays at distance at least `n` from 0 and uses fewer than `n` edges, all of them not yet revealed. These edges are independent of what was revealed. So

    v_n(x)  ≤  Σ_y s_n(y) u_n(x - y),    and    max v_n  ≤  M_n max_x s_n(x).

Let `T_n = (u_n * u_n * u_n)(0)`. Replacing `u_(2n)` by `u_n` in one factor after the other and using (1),

    T_(2n) - T_n  ≤  3 (v_n * u_(2n) * u_(2n))(0)  ≤  3 M_(2n)^2 max v_n  ≤  3 M_(2n)^3 max_x s_n(x).

Since `u_1` is 1 at 0 and 0 elsewhere, `T_1 = 1`. And `T_n` increases to `T`. Summing over `n = 1, 2, 4, ...` proves the claim. QED
