---
rg: 2
id: small-motions-of-old-points-give-transitivity-proof
kind: route
title: "Correct step by step; each correction is small on finitely many vectors and on their images, so the products and their inverses converge"
target: small-motions-of-old-points-give-transitivity
requires: []
---

Let `x, x'` be unit vectors, and let `y_1, y_2, ...` be dense in `X`. We build isometries `g_0 = 1, g_1, g_2, ...` in `G`.

**One step.** Let `g_k` be given. Choose `e = e_k > 0` very small and then `m` so large that `y_1, ..., y_k` and `g_k y_1, ..., g_k y_k` are at distance less than `e` from `X_m`, and that there are `p, p'` in `V_m` with `|p - g_k x| <= e` and `|p' - x'| <= e`. Take `t` for `p, p'` and put `g_(k+1) = t g_k`. Then

    |g_(k+1) x - x'| <= |t g_k x - t p| + |p' - x'| <= 2 e_k.

**The corrections are small.** For `k >= 1` we have `|p - p'| <= |g_k x - x'| + 2 e_k <= 2 e_(k-1) + 2 e_k`. For `i <= k`

    |g_(k+1) y_i - g_k y_i| = |t g_k y_i - g_k y_i|,
    |g_(k+1)^(-1) y_i - g_k^(-1) y_i| = |t^(-1) y_i - y_i| = |y_i - t y_i|.

Both `g_k y_i` and `y_i` are within `e_k` of a vector of `X_m`, and there `t` moves a vector `y` by at most `w(|p - p'|) |y|`. So both numbers are at most `w(|p - p'|) (|y_i| + e_k) + 2 e_k`. Choose the `e_k` so small that the sum of these bounds over `k` is finite for each `i`. This is possible, because `w(d)` tends to 0.

**The limit.** So `g_k y_i` and `g_k^(-1) y_i` converge for every `i`. As all these maps are isometries and the `y_i` are dense, `g_k` and `g_k^(-1)` converge at every point of `X`. The limits are inverse to each other. So the limit `g` of the `g_k` is an isometry of `X` onto itself, and `gx = x'`. QED
