---
rg: 2
id: frankl-boundary-bias-powers-of-two-proof
kind: route
title: The bound with the largest imbalance up to density one sixteenth, and three densities done before
target: frankl-boundary-bias-powers-of-two
requires: [frankl-max-bias-edge-isoperimetry, frankl-boundary-bias-small-cases]
---
Write N = 2^n, m = max_i |d_i| and D = sum_i |d_i|. By definition k log2(N/k) = nk - k log2 k = b(k) - g(k).

(a) Let k = 2^j, j <= n - 1. An initial segment of size 2^j is a j-dimensional subcube, so 2e(k) = jk = k log2 k and g(k) = 0. If j <= n - 4, frankl-max-bias-edge-isoperimetry reads |∂A| >= b(k) + k - m, and m <= D. If j is n - 1, n - 2 or n - 3, the inequality with D is frankl-boundary-bias-small-cases (B).

(b) g(k) >= 0 says 2e(k) <= k log2 k, the classical edge-isoperimetric inequality. For the upper bound let c = 2 - log2 3 and use induction on k; g(1) = 0. Write k = 2^p + r with 0 <= r < 2^p. Initial segments of the binary order are optimal, and the one of size k consists of a p-dimensional subcube and an initial segment of size r in a parallel copy, so 2e(k) = p 2^p + 2e(r) + 2r. For r = 0, g(k) = 0. For r > 0 put x = r/2^p. With 2e(r) = r log2 r - g(r) and g(r) <= c r,

    g(k) = 2^p [ (1+x) log2(1+x) - x log2 x - 2x ] + g(r) <= 2^p [ ... ] + c r.

The bracket is a concave function of x with derivative log2((1+x)/x) - 2, so its maximum is at x = 1/3, where it equals (4/3) log2(4/3) + (1/3) log2 3 - 2/3 = 2 - log2 3 = c. Hence g(k) <= c 2^p + c r = c k.

Now frankl-max-bias-edge-isoperimetry gives |∂A| >= k log2(N/k) + k - m = b(k) - g(k) + k - m. If D - m >= g(k), the right side is at least b(k) + k - D. And 2 - log2 3 = 0.41503... < 0.4151.
