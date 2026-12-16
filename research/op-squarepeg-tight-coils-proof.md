---
rg: 2
id: op-squarepeg-tight-coils-proof
kind: route
title: Rotate a rectangle with three corners on the arm; its action is first negative, later positive, and tends to zero
target: op-squarepeg-tight-coils
requires: []
---
**Idea.** Take rectangles with three corners on three chosen turns of the arm and let the diagonal rotate for ever. The fourth corner is off the arm
unless there is an inscribed rectangle, so it stays on one side of its turn. Then the alternating sum `Phi` of the
areas swept by the four corners is strictly monotone. It tends to `0`, so it has a constant sign. But for a good choice of the turns it is negative at one moment and positive later.

**Notation.** `w = e^{i tau}`, `(c_0, c_1, c_2, c_3) = (1, w, -1, -w)`. The points `z_k = m + c_k d`, `m, d` in `C`, `d != 0`, are the corners, in order,
of a rectangle with centre `m` and angle `tau` between the diagonals. Constants `C` depend on `tau` only and may change from line to line.
Let `n_1, n_3 >= 0` be integers and

`o_0 = 0`, `o_1 = tau + 2 pi n_1`, `o_3 = pi + tau + 2 pi n_3`, `o_2 = pi + 2 pi (n_1 + n_3 + 1)`.

Then `e^{i o_k} = c_k`, `o_2` is the largest, and

(0) `o_2 - o_3 = o_1 + kappa`, where `kappa = 2 pi - 2 tau > 0`.

**Step 1: rectangles with three corners on the arm.** There are `delta_0 > 0` and `C`, depending on `tau` only (not on `n_1, n_3`), such that the following holds for `0 < delta <= delta_0`. Let
`psi_1 >= theta0 + 1` and suppose

(1) `|g'/g| <= delta` on `[psi_1 - 1, oo)`, and `|log g(theta) - log g(psi)| <= delta` whenever `psi >= psi_1` and `psi - 1 <= theta <= psi + o_2 + 1`.

Then for every `psi >= psi_1` there are `rho > 0` and `zeta` in `C`, `|zeta| <= C delta`, depending `C^1` on `psi`, such that with `d = rho e^{i psi}`, `m = zeta d`,
`z_k = m + c_k d = (c_k + zeta) d` and

(2) `u_k = psi + o_k + arg(1 + zeta/c_k)` (principal value), `k = 0, 1, 2, 3`,

we have `|z_k|^2 = g(u_k)` for `k = 0, 1, 2`. Moreover `|u_k - psi - o_k| <= C delta <= 1/4` and `u_k'(psi) >= 1/2` for all four `k`. If at a single `psi` the second half of (1) holds with a smaller `delta' < delta`
in place of `delta`, then `|zeta| <= C delta'` and `|u_k - psi - o_k| <= C delta'` at this `psi`.

*Proof.* Write `rho = sqrt(g(psi)) e^s`. The three equations are `2 s + 2 log|c_k + zeta| = h_k(psi, zeta)` with `h_k = log g(u_k) - log g(psi)`, `k = 0, 1, 2`. As `|c_k| = 1`,
`2 log|c_k + zeta| = 2 Re(zeta conj(c_k)) + q_k(zeta)` with `|q_k| <= C|zeta|^2` and `|grad q_k| <= C|zeta|` for `|zeta| <= 1/4`. The linear map
`(s, zeta) -> (2 s + 2 Re(zeta conj(c_k)))_{k = 0,1,2}` from `R^3` to `R^3` is invertible: from the values for `k = 0, 2` one gets `s` and `Re zeta`, and then `k = 1` gives
`Im zeta`, because `sin tau != 0`. For `|zeta| <= 1/4` the `u_k` lie in the window of (1), so `|h_k| <= delta` and `h_k` is Lipschitz in `zeta` with constant `C delta`. So the system is a fixed point
equation for a contraction that maps the closed ball of radius `C delta` in `R^3` into its interior, if `delta` is small. The solution is unique in the ball and lies in its interior, so near each `psi` it is the solution given by the implicit function theorem, and it is `C^1` in `psi`. If `|h_k| <= delta'` at a given `psi`, the same map
preserves the ball of radius `C delta'`, so the solution lies in it. The partial derivative of `h_k` in `psi` is `(g'/g)(u_k) - (g'/g)(psi)`, at most `2 delta` in absolute value, so `|zeta'| <= C delta`. This gives the bounds for `u_k` and `u_k'`, also for `k = 3`. QED.

Since `arg z_k = u_k` mod `2 pi`, we have `z_k = z(u_k)` for `k = 0, 1, 2`. Put `E(psi) = |z_3|^2 - g(u_3)`. If `E(psi) = 0`, then also `z_3 = z(u_3)`, and
`z_0, z_1, z_2, z_3` is a rectangle inscribed in the arm, with angle `tau` between the diagonals, non-degenerate since `rho > 0`, with all parameters `>= psi_1 - 1`.

**Step 2: the identity.** For any `C^1` family of rectangles `z_k = m + c_k d`,

`sum_k (-1)^k conj(z_k) z_k' = sum_k (-1)^k (conj(m) m' + |c_k|^2 conj(d) d') + conj(m) d' sum_k (-1)^k c_k + conj(d) m' sum_k (-1)^k conj(c_k) = 0`,

because `|c_k| = 1` and `1 - w + (-1) - (-w) = 0`. The imaginary part of `conj(z_k) z_k'` is `|z_k|^2 u_k'`. Hence
`g(u_0) u_0' - g(u_1) u_1' + g(u_2) u_2' = |z_3|^2 u_3'`. Let `G` be a primitive of `g` and

(3) `Phi = G(u_0) - G(u_1) + G(u_2) - G(u_3) = - int_{u_0}^{u_1} g + int_{u_3}^{u_2} g`. Then `Phi'(psi) = E(psi) u_3'(psi)`, with `u_3' >= 1/2`.

**Step 3: `Phi(psi)` tends to `0`, and is positive for all large `psi`.** The integrals in (3) are over intervals within `o_2 + 1` of `psi`, of bounded length, and `g -> 0`, so `Phi -> 0`. The offsets being fixed and `g'/g -> 0`,
the second half of (1) holds at `psi` with some `delta'(psi) -> 0`. So by Step 1 and (0) the first interval has length `o_1 + o(1)`, the second `o_1 + kappa + o(1)`, and on both `g = g(psi)(1 + o(1))`. Hence `Phi(psi) = g(psi)(kappa + o(1))`.

**Step 4: a choice with `Phi(psi_1) < 0`.** Fix `delta = min(delta_0, 1/2)` and then `n_1` with `L := o_1 = tau + 2 pi n_1 >= 27/delta`. Choose `epsilon > 0` with
`epsilon (L + 20) <= delta/16`, and `X` with `X >= Theta + 1`, `X >= theta0 + 1` and `|g'/g| <= epsilon` on `[X - 1, oo)`. For `B >= 0` put

`S(B) = sup { log g(psi) - log g(psi + t) : psi >= X, 0 <= t <= B }`.

`S(0) = 0`, `S` is non-decreasing and Lipschitz with constant `epsilon`, and `S(B) -> oo` because `log g -> -oo`. Choose `B` with `S(B) = delta/2`. For `t <= B` the difference
is at most `B sup_{[psi, oo)} |g'/g|`, which tends to `0` as `psi -> oo`; so the supremum is attained, at some `psi* >= X` and `t* <= B`:

(4) `g(psi* + t*) = e^{-delta/2} g(psi*)`. Here `t* >= delta/(2 epsilon) >= 8(L + 20)`.

Put `psi_1 = psi*` and let `n_3 >= 0` be the integer with `t* <= o_3 < t* + 2 pi`. Then `o_2 = o_1 + o_3 + kappa <= B + L + 4 pi`.

*Condition (1) holds.* Let `psi >= psi_1` and `psi - 1 <= theta <= psi + o_2 + 1`. For `theta <= psi` the difference of the logarithms is at most `epsilon`. Let `theta = psi + t`, `t >= 0`. By the choice of `B` and
`t <= B + L + 4 pi + 1`, `log g(psi) - log g(theta) <= delta/2 + epsilon(L + 4 pi + 1) <= delta`. In the other direction write `t = 2 pi j + s` with `0 <= s < 2 pi`; by hypothesis 2,
`g(theta) <= g(psi + s) <= e^{2 pi epsilon} g(psi)`, so `log g(theta) - log g(psi) <= delta`.

*The sign.* In (3) at `psi_1`, the first interval has length at least `L - 1` and lies within `L + 2` of `psi_1`. The second has length at most `L + kappa + 1 <= L + 2 pi + 1`, and lies within
`L + 20` of `psi_1 + t*`. By (4), with `g_1 = g(psi_1)` and `epsilon(L + 20) <= delta/16`,

`Phi(psi_1)/g_1 <= -(L - 1)(1 - delta/16) + (L + 2 pi + 1) e^{-delta/2 + delta/16} <= -L + 1 + L delta/16 + (L + 2 pi + 1)(1 - 3 delta/8) <= 2 pi + 2 - 5 delta L/16 < 0`,

where `e^{-7 delta/16} <= 1 - 3 delta/8` for `delta <= 1/2`, and `L >= 27/delta`.

**Step 5: conclusion.** With the choice of Step 4 suppose that `E` has no zero on `[psi_1, oo)`. Then `E` has a constant sign, and by (3) `Phi` is strictly monotone on `[psi_1, oo)`.
But `Phi(psi_1) < 0`, `Phi > 0` later, and `Phi -> 0` at the end: a contradiction. So `E` has a zero, and by Step 1 there is an inscribed rectangle with all parameters `>= psi_1 - 1 >= Theta`. QED.

**The sentence on Jordan curves.** The rectangle found for `Theta` lies in the disc of radius `sup_{s >= Theta} sqrt(g(s))`, which tends to `0`, and has positive size. So each neighbourhood of `0` contains infinitely many.

**Remark.** `Phi` is the action, in the sense of Greene and Lobb, of a rectangle of which one corner is not on the curve. So the quantity that finds the rectangles near the wild end of the arm is
not their number but the area between their corners.
