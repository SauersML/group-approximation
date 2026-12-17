---
rg: 2
id: matrix-law-statements-hold-in-hyperlinear-groups-proof
kind: route
title: "The moments of good matrix models converge to those of the group von Neumann algebra, and closed statements survive the limit"
target: matrix-law-statements-hold-in-hyperlinear-groups
requires: []
---

Write `tr` for the normalized trace of matrices, `t` for the trace of `L(G)`, and `|x|_2 = tr(x*x)^(1/2)`.

**1. Hyperlinear groups.** Let `s_1, s_2, ...` be the elements of `S`. `G` is hyperlinear, so for each `k` there are `n` and unitaries `f(g)` in `U(n)`, for `g` in the ball `B_k` of radius `k` over `s_1, ..., s_k`, with `f(1) = 1`, `|f(g)f(h) - f(gh)|_2 < 1/k^2` whenever `g, h, gh` are in `B_k`, and `|tr f(g)| < 1/k` for `g` in `B_k` other than 1. (This is one of the usual equivalent definitions; the small traces come from tensor powers.) Put `u_s = f(s)` for `s = s_1, ..., s_k`, and `u_s = 1` for the others.

Let `v` be a fixed word. For large `k` the 2-norm distance between `v(u)` and `f(v)` is at most a constant, depending on `v`, times `1/k^2`. So `tr v(u)` tends to 1 if `v = 1` in `G`, and to 0 otherwise. These are the values of `t` on `L(G)`. By linearity all moments of `p_i(u)` tend to the moments of `p_i` in `L(G)`, for every `i`. All these laws live on the interval of radius `|p_i|_1`, the sum of the absolute values of the coefficients. So they converge weakly, by the theorem of Weierstrass. `Law(u)` lies in `C`, and `C` is closed. This is part 1.

**2. The corner.** Let `Z` be the value at `u` of a word for `z`. Its law tends to the uniform one on the `m`-th roots of 1, by the moments of `Z`. Let `P` be the spectral projection of `Z` for a closed arc around `c` that contains no other `m`-th root of 1 and has `c` in its interior. Then `tr P` tends to `1/m`. Let `e(x) = (1/m) sum_j c^(-j) x^j`, `j = 0, ..., m-1`. On the `m`-th roots of 1 this polynomial is 1 at `c` and 0 elsewhere, so `|P - e(Z)|_2` tends to 0. As `z` is central, `|Z u_s - u_s Z|_2` tends to 0, so the same holds for `e(Z)` and for `P`.

Let `T = P u_s P`, a contraction in the corner `P M_n P`. Then `|P - T*T|_2 = |P u_s* (1-P) u_s P|_2` tends to 0. Let `V_s` be a unitary of the corner with `T = V_s |T|`. As `0 <= 1 - x <= 1 - x^2` for `x` in `[0,1]`, we get `|V_s - T|_2 = |P - |T||_2 <= |P - T*T|_2`, which tends to 0.

So for each word `v` the number `tr(v(V)) / tr P`, with `v(V)` computed in the corner, has the same limit as `tr(v(u) P) / tr P`, which is `t(v e(z)) / t(e(z))`. This is the normalized trace of `v` in the corner of `L(G)` where `z = c`. The `V_s` are unitary matrices of size `rank P`. Conclude as in part 1.

**3. One sum.** For `G = 1` there is nothing to show. Otherwise `L(G)` sits, with its trace, in `L(G * Z)`, which is a II_1 factor because `G * Z` has infinite conjugacy classes. By H. Bercovici, B. Collins, K. Dykema, W. S. Li and D. Timotin, *Intersections of Schubert varieties and eigenvalue inequalities in an arbitrary finite factor*, arXiv:0805.4817, Theorems 0.1 and 0.2, there are self-adjoint `A', B'` in a tracial ultrapower of the hyperfinite II_1 factor such that `A', B', A' + B'` have the laws of `a, b, a + b`. They are limits in moments of self-adjoint matrices with bounded norms. The statement is closed, so it holds for `a, b, a + b`. QED

*About the source of part 3.* The author of this page has not opened the paper. The numbers of the theorems are those given in `tree-coupled-yes-no-games-proof`, and a web search confirmed what the paper proves.
