---
rg: 2
id: op-squarepeg-coils-of-a-shape-proof
kind: route
title: One of the finitely many squares of the shape has odd multiplicity and survives small perturbations
target: op-squarepeg-coils-of-a-shape
requires: [op-squarepeg-mod2-count-lemma]
---
For a continuous curve `c` defined on an interval and four parameters `u = (u_0, u_1, u_2, u_3)` in it, with `z_i = c(u_i)`, `d_0 = z_0 - z_2`, `d_1 = z_1 - z_3`, put as in `op-squarepeg-mod2-count-lemma`
`F_c(u) = (z_0 - z_1 + z_2 - z_3, |d_0|^2 - |d_1|^2, d_0.d_1)` in `R^4`. If `F_c(u) = 0` and `d_0 != 0`, then `z_0, z_1, z_2, z_3` are the corners of a non-degenerate square, in their order round it.

By item 3 of the lemma there is `e0 > 0` such that `K` has no cyclic square of size `<= e0`, and the number of cyclic squares of `K`, counted with multiplicity mod 2, is `1`. There are finitely many of them, and the count is additive (item 1). So one of them has odd multiplicity. Let
`0 <= s_0 < 1` and `s_0 < s_1 < s_2 < s_3 < s_0 + 1` be its parameters, for one choice of the first corner, and `v = (s_0 + 1, s_1 + 1, s_2 + 1, s_3 + 1)`. Its coordinates lie in `[1, 3)`, are increasing and span less than `1`.

`v` is an isolated zero of `F_k` in `R^4`: the zeros of `F_k` with increasing coordinates that span less than `1` are the lifts of the cyclic squares of `K`, a discrete set, and `d_0 != 0` at each of them because `k` is injective mod 1. The multiplicity of the square is, by definition, the number mod 2 of zeros near it of a generic perturbation of the
section given by `F_k`; in the coordinates `u` near `v` the flat bundle is trivial, so this is the mod 2 degree at `0` of `F_k` on a small closed ball `B` round `v`. Choose `B` in `(0, 3)^4`, so small that `v` is the only zero in `B`, that all points of `B` have increasing coordinates that span less than `1`, and that
`d_0 != 0` on `B`. The degree is `1`.

Put `c_n(s) = sigma_n(z(tau_n + s))`, `0 <= s <= 3`. Then `F_{c_n} -> F_k` uniformly on `B`. For large `n` therefore `F_{c_n}` has no zero on the boundary of `B` and the same degree, so it has a zero `u` in `B`, and for large `n` also `d_0 != 0` there. So `c_n(u_0), ..., c_n(u_3)` are the corners of a square in their order round it. The similarity
`sigma_n^{-1}` carries it to a square with corners `z(tau_n + u_i)`, again in their order round it. QED.

**The example.** For `K` star-shaped with `k(s) = R(s) e^{2 pi i s}`, `R` continuous, positive and 1-periodic, the arm meets the ray of angle `2 pi s` in the points of radius `rho(s + j) R(s)`, which are strictly decreasing in the integer `j`; so it is simple. As `rho` decreases and `rho(t+1)/rho(t) -> 1`,
`rho(t + s)/rho(t) -> 1` uniformly for `0 <= s <= 3`. With `tau_n = n` and `sigma_n(z) = z/rho(n)` we get `sigma_n(z(n + s)) = (rho(n + s)/rho(n)) k(s) -> k(s)`. An ellipse is smooth, so locally monotone. The corners of a square inscribed in an ellipse with half axes `a != b` and centre `0`: both diagonals have the same length and are
perpendicular. If `m` is the centre of the square and `m + d`, `m - d` lie on the ellipse `q(z) = 1`, `q(x, y) = x^2/a^2 + y^2/b^2`, then `m` is orthogonal to `d` for the bilinear form of `q`; the same holds for `i d`, so `m = 0`. Then `q(d) = q(i d) = 1` gives `|x| = |y|` for `d = (x, y)`, since `a != b`. So there is exactly one square, and it is
cyclic because an ellipse is convex. QED.
