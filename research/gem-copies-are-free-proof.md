---
rg: 2
id: gem-copies-are-free-proof
kind: route
title: What one room sees of the move in all rooms is what it sees of the move in this room alone; these vectors are perpendicular, and Bessel's inequality adds them up
target: gem-copies-are-free
requires: []
---
Notation as on the page `gem-copies-are-free`. The steps below stood on that page when they were reviewed.

1. If `g^2 = 1`, then `0 = b(1) = b(g) + g b(g)`. So `g` turns `b(g)` into its negative.
2. If moreover `g` lies in `A^i`, then `P_i g = P_i`, so `P_i b(g) = P_i g b(g) = -P_i b(g)`, and this is `0`.
3. `s_+ s_i` commutes with `s_i`, so `s_+` does, and `g = s_+ s_i` has square `1`. By 2, `P_i b(s_+) = P_i b(g) + P_i g b(s_i) = P_i b(s_i)`. Call this vector `y_i`.
4. For `k != i` the move `s_k` fixes `y_i`, as `s_k` lies in `A^i`. It turns `y_k` into its negative, as it does this with `b(s_k)` and commutes with `P_k`. So `<y_i, y_k> = 0`.
5. `<b(s_+), y_i> = |y_i|^2` by 3. For finitely many `i`, `0 <= |b(s_+) - sum y_i|^2 = |b(s_+)|^2 - sum |y_i|^2`.
