---
rg: 2
id: op-squarepeg-infinite-coils-proof
kind: route
title: On a coil without rectangles the action of a sliding rectangle is almost constant, which forbids the turns to tighten
target: op-squarepeg-infinite-coils
requires: []
---
**Idea.** Slide a small rectangle along the coil with three corners on three chosen turns. If the coil has no inscribed rectangle, the fourth corner stays between the same two neighbouring turns as long as the chosen turns are close together. So the alternating sum of the areas swept by the
corners is trapped between a decreasing and an increasing function that differ by the area of one turn: it is constant up to one turn. This holds for every choice of the three turns. Where many turns lie close together the sum counts turns: it is
(number of turns between two corners) minus (number between the other two), times the area of a turn. Where the turns begin to be close, and where they cease to be, the same constant can be computed again, and the results do not agree.

**Notation.** `|p| <= M`, `M >= 1`. `R_j(theta) = R(theta + 2 pi j)`, `T_j(theta) = T(theta + 2 pi j)`, defined when the parameter is `>= theta0`; `j` may be negative. `R_{j+1} < R_j`. `s_L(theta) = log R(theta) - log R_L(theta) > 0`, increasing in `L`.
`w = e^{i tau}`, `(c_0, c_1, c_2, c_3) = (1, w, -1, -w)`. For `d != 0` the points `z_k = m + c_k d` are the corners in order of a rectangle with angle `tau` between the diagonals. With `v = z_1 - z_0` and `lambda = (c_2 - c_0)/(c_1 - c_0) = 2/(1 - w)`,

(0) `z_1 = z_0 + v`, `z_2 = z_0 + lambda v`, `z_3 = z_0 + (lambda - 1) v`, and `Im lambda != 0`.

Every `v != 0` gives such a rectangle. `C` denotes constants, which may change from line to line; up to formula (6) they depend on `M` and `tau` only. `O(x)` means at most `C x` in absolute value.

**Step 0: turn areas.** `T' = (R_1^2 - R^2)/2 < 0`, so `T` is strictly decreasing. As `R(phi) <= e^{M|phi - psi|} R(psi)`, `T(theta)` and `R(theta)^2` are comparable, with constants depending on `M`; and `R(theta') <= C R(theta)` for `theta' >= theta`.

(1) If `0 < x <= 1`, `j < k` and `log R_j(theta) - log R_k(theta) >= x`, then `T_j(theta) - T_k(theta) >= x^2 R_k(theta)^2/(16 M)`.

Indeed for `0 <= t <= x/(4M)` the difference of the logarithms at `theta + t` is at least `x/2`, so there `R_j^2 - R_k^2 >= (e^x - 1) R_k^2 >= x e^{-1/2} R_k(theta)^2`; elsewhere `R_j^2 - R_k^2 > 0`.

If `T(theta + 2 pi L) <= q T(theta)` for all large `theta`, with some `L` and `q < 1`, then `int R dtheta < oo`, because `int_theta^{theta + 2 pi} R <= (4 pi T(theta))^{1/2}` and these numbers decay geometrically. The length is `int R (1 + p^2)^{1/2} < oo`. So from now on assume that this is not so:

(2) for every `L`, `mu > 0` and `Theta` there is `theta >= Theta` with `T(theta + 2 pi L) > (1 - mu) T(theta)`.

*Suppose that no rectangle with angle `tau` has its four corners on the coil with parameters `>= Theta`.* We derive a contradiction. Replacing `theta0` we may take `Theta = theta0`.

**Step 1: nearby turns are nearly parallel.** Let `nu` be the unit tangent of the coil at `z(theta)`, and use coordinates `z = z(theta) + nu (x + i y)`; `y` increases inwards. *For every `eps > 0` there is `rho > 0`, depending on `eps`, `M` and the modulus of continuity of `p`, such that for all large `theta`
the part of the coil in the disc `D` of centre `z(theta)` and radius `rho R(theta)` is contained in disjoint `C^1` graphs `y = Y_j(x)`, `|x| <= rho R(theta)`, with `|Y_j'| <= eps`, tangent directions within `eps` of `nu`, where `Y_j` belongs to the turn `phi -> R_j(phi) e^{i phi}`, `phi` near `theta`.*

*Proof.* The direction of the coil at the parameter `u` is `u + arg(p(u) + i)`, so it is enough to compare slopes. Suppose the turn `j != 0` has a point in `D`, at the angle `phi_1`. Then `|phi_1 - theta| <= 2 rho`, and for `|phi - theta| <= 6 rho` the function `f = |log R_j - log R_0|` is at most `C rho`. It has no zero, and `|f'| = |p_j - p_0|`, where
`p_j(phi) = p(phi + 2 pi j)`. Let `omega` be a modulus of continuity of `p`. If `|f'(phi)| = s > 0`, choose `eta <= 1` with `2 omega(eta) <= s/2`. Moving from `phi` by `eta` in the direction in which `f` decreases, `f` decreases by at least `s eta/2`; so `f(phi) > s eta/2`. Hence `f <= C rho` forces `|p_j - p_0|` to be small, uniformly,
when `rho` is small. Also `|p_0(phi) - p(theta)| <= omega(6 rho)`. So all directions on the arc `|phi - theta| <= 6 rho` of the turn `j` are within `eps/2` of `nu`. This arc contains the point at the angle `phi_1`, which is in `D`, and continues for an angle at least `4 rho` on both sides, so it is a graph over `|x| <= rho R(theta)`. For large `theta` all parameters used are `>= theta0`, since `R -> 0`. QED.

Let `h_j = Y_j(0)`, the *depth* of the turn `j` at `theta`; `h_0 = 0`. The ray from `z(theta)` to `0` makes with `nu` an angle whose sine is `(1 + p(theta)^2)^{-1/2} >= 1/(2M)`, so for small `eps` it crosses the graphs in the order of `y`. Hence `h_j` increases with `j`. The ray meets the turn `j` at the distance `R(theta)(1 - e^{-s_j(theta)})`. So, if the turns `0, ..., L` pass through `D` near its centre,

(3) `h_k - h_j = R(theta) (e^{-s_j(theta)} - e^{-s_k(theta)}) (1 + p(theta)^2)^{-1/2} + O(eps h_L)` for `0 <= j <= k <= L`.

**Step 2: sliding rectangles.** We fix `eps`, depending on `M` and `tau`, so small that all terms `O(eps h_L)` in (3) and below are at most `h_L/100` that the contraction below works, and that (5) holds once `s*` is small as well; then `rho` by Step 1; then `s* in (0, 1/10)` so small that `s_L(theta) <= s*` implies that everything below happens in `D` and that (5) holds. In (3) and in all terms `O(eps ...)`, `O(eps + s*)` and in `|v| <= C h_L` below the constants depend on `M` and `tau` only. From (7) on, `C` and `kappa > 0` may also depend on `eps`, `rho`, `s*`; they never depend on `L` or on the
numbers `Q`, `K` chosen later.

Let `theta` be large, `s_L(theta) <= s*`, `0 <= a <= b <= L`, `b >= 1`. We look for a rectangle with `z_0 = z(theta)`, `z_1` on the turn `a`, `z_2` on the turn `b`. With `v = nu (x + i y)` the conditions are `y = h_a + O(eps |v|)` and `Im(lambda (x + i y)) = h_b + O(eps |v|)`, where the error terms are Lipschitz in `v` with constant `O(eps)`. As `Im lambda != 0`, the linear part is invertible, and there is exactly one solution
with `|v| <= C h_L`, lying inside this ball. `v != 0`, because `h_b > 0`. The two curves in the `v`-plane cross transversally, so `v` is a `C^1` function of `theta` on each interval where `s_L <= s*`. By (0),

(4) the depth coordinate of `z_3` is `y(z_3) = y(z_2) - y(z_1) = h_b - h_a + O(eps h_L)`.

Let `alpha_k` be the argument of `z_k` near `theta`; `|alpha_k - theta| <= 1/4`.

(5) `alpha_k'(theta) >= 1/2` for `k = 0, 1, 2, 3`.

Indeed `z_1' = z_0' + v'` and `z_2' = z_0' + lambda v'` are tangent to the coil at `z_1`, `z_2`, so their directions are within `eps` of `+-nu`, and `z_0'` is a multiple of `nu`. So `Im(conj(nu) v')` and `Im(conj(nu) lambda v')` are `O(eps (|z_0'| + |v'|))`, hence `v' = O(eps |z_0'|)`. So `z_k'/z_k = (z_0'/z_0)(1 + O(eps + s*))`, and `Im(z_0'/z_0) = 1`, `|z_0'/z_0| <= 1 + M`.

*The place of the fourth corner.* The four points are distinct, and three are on the coil. By assumption `z_3` is not on the coil. So there is a unique integer `c` with `R_{c+1}(alpha_3) < |z_3| < R_c(alpha_3)` (for large `theta`, since `|z_3| <= 2 R(theta)` is small). As `R_{c+1}(alpha_3) < 2 R(theta)`, the parameter `alpha_3 + 2 pi (c + 1)` is large too, so all turns `j >= c` are defined at `theta`, also when `c < 0`. The integer `c` is locally constant in `theta`, so **`c` is constant on every interval on which `s_L <= s*`**. For `0 <= j <= L`, by (4) and Step 1,

(6) if `j <= c` then `h_j <= h_b - h_a + h_L/100`; if `j >= c + 1` then `h_j >= h_b - h_a - h_L/100`.

*The action.* Let `A` be a primitive of `R^2/2`, and

`Phi(theta) = A(alpha_0) - A(alpha_1 + 2 pi a) + A(alpha_2 + 2 pi b) - A(alpha_3 + 2 pi c)`.

For a `C^1` family of rectangles `sum_k (-1)^k conj(z_k) z_k' = 0`: insert `z_k = m + c_k d` and use `|c_k| = 1`, `sum_k (-1)^k c_k = 0`. The imaginary part is `sum_k (-1)^k |z_k|^2 alpha_k' = 0`. Hence

(7) `Phi' = (1/2)(|z_3|^2 - R_c(alpha_3)^2) alpha_3' < 0`, and `(Phi - T(alpha_3 + 2 pi c))' = (1/2)(|z_3|^2 - R_{c+1}(alpha_3)^2) alpha_3' > 0`.

So for `theta < theta'` in one interval on which `s_L <= s*`,

(8) `0 <= Phi(theta) - Phi(theta') <= T(alpha_3(theta) + 2 pi c) <= C R(theta)^2`.

For the last bound, `R_c <= e^{2 pi M} R_{c+1} <= e^{2 pi M} |z_3|` at the angle `alpha_3`. We write `sum_{[m, n)}` for a sum over `m <= j < n` if `m <= n`, and for minus the sum over `n <= j < m` if `n < m`. Replacing each `alpha_k` by `theta` in `Phi` changes it by `O(R(theta)^2)`, so

(9) `Phi(theta) = sum_{[c, b)} T_j(theta) - sum_{[0, a)} T_j(theta) + O(R(theta)^2)`.

From (8) and (9), for `theta < theta'` in one interval on which `s_L <= s*`,

(10) `sum_{[c, b)} (T_j(theta) - T_j(theta')) = sum_{[0, a)} (T_j(theta) - T_j(theta')) + O(R(theta)^2)`.

All differences here are positive, and (10) holds for *every* pair `(a, b)`, with its own `c = c(a, b)`. As `sum_{[c, b)} = sum_{[0, b)} - sum_{[0, c)}`, (10) is symmetric in `a` and `c`.

**Step 3: three moments.** Let `Theta_1` be so large that Steps 1 and 2 hold for `theta >= Theta_1`. Let `L` be large. `s_L(Theta_1) >= s*` for large `L`, as `R -> 0`. By (2) there is `theta' > Theta_1` with `T(theta' + 10 pi L) > (1 - L^{-2}) T(theta')`. By (1), `s_L <= C/L < s*` on `[theta', theta' + 8 pi L]`. Put

`theta_2 = theta' + 4 pi L`, `T_* = T(theta_2)`, `alpha` = the last `theta < theta_2` with `s_L(theta) = s*`, `beta` = the first `theta > theta_2` with `s_L(theta) = s*`, or `beta = oo` if there is none.

Then `Theta_1 <= alpha < theta'`, `beta > theta' + 8 pi L`, `s_L <= s*` on `[alpha, beta]`, and

(11) `|T_j(theta_2) - T_*| <= C T_*/L^2` for `|j| <= 2L`.

**Step 4: the beginning, `theta = alpha`.** Let `r = R(alpha)`, `X_j = T_j(alpha) - T_j(theta_2) > 0`, and `x_j = h_j/h_L` at `theta = alpha`, `0 <= j <= L`; so `0 = x_0 < ... < x_L = 1`. By (10) with `theta = alpha`, `theta' = theta_2`,

(12) `sum_{[c, b)} X_j = sum_{[0, a)} X_j + O(r^2)` for all `0 <= a <= b <= L`, `b >= 1`, `c = c(a, b)`.

By (11), `X_j = T_j(alpha) - T_* + O(r^2/L^2)` for `|j| <= 2L`. So on this range `X_j` is non-increasing up to errors `O(r^2/L^2)`, and `X_j <= C r^2` for `0 <= j <= 2L`. By (1) and (3), as `s_L(alpha) = s*`, there is `kappa > 0` with

(13) for large `L`, `X_j - X_k >= kappa r^2` if `0 <= j < k <= L` and `x_k - x_j >= 1/20`. In particular `X_j >= kappa r^2` if `0 <= j <= L`, `x_j <= 19/20`, and (with a smaller `kappa`) if `-2L <= j < 0` and the turn `j` is defined at `alpha`.

**Claim.** *There is a constant `C_2` such that for every `Q`, if `L` is large enough, there is `a` with `1 <= a < L` such that `c = c(a, L)` satisfies `-C_2 <= c < L` and `q := L - a - c >= Q`.*

Let `S = sum_{[0, L)} X_j`, and let `K` be a large number, depending on `Q`, chosen in case 2.

*Case 1: `S < K r^2`.* By (13) at most `K/kappa` of the indices `0, ..., L - 1` have `x_j <= 19/20`. Let `a` be the first index with `x_a >= 1/2`; so `1 <= a <= K/kappa`. By (6), `x_j <= 0.51` for `0 <= j <= c`; so `c < L`, and `c <= K/kappa`. If `c < 0`, (12) says `sum_{[c, 0)} X_j + sum_{[a, L)} X_j = O(r^2)`, a sum of positive terms, those with
`-2L <= j < 0` being at least `kappa r^2`; so `|c| <= C_2` for large `L`. And `q >= L - 2K/kappa >= Q` for large `L`.

*Case 2: `S >= K r^2`.* (i) Divide `[0, 1]` into 20 intervals of equal length. For one of them the indices `j < L` with `x_j` in it, `a' <= j <= b'`, carry at least `S/20` of the sum, so `sum_{[a', b')} X_j >= S/20 - C r^2 > 0`. Let `a_1 = c(a', b')`. By (12), `sum_{[0, a_1)} X_j = sum_{[a', b')} X_j + O(r^2) >= S/40`, if `K` is large. So `a_1 > 0`; and by (6), `x_j <= 0.06` for `0 <= j <= a_1`, so `a_1 < L`.

(ii) Let `b_2 <= L` be the first index with `x_{b_2} >= 1/5`; `b_2 > a_1 >= 1`. Let `c_2 = c(a_1, b_2)`. By (6), `x_j >= 0.2 - 0.06 - 0.01 = 0.13` for `c_2 + 1 <= j <= L`, `j >= 0`; as `x_0 = 0`, `c_2 >= 0`. By (12), `sum_{[c_2, b_2)} X_j >= S/40 - C r^2` is larger than any single `X_j`, `0 <= j <= L`, if `K` is large, so `c_2 + 1 < b_2`. Put `a = c_2 + 1`. Then `0.13 <= x_a < 0.2`, so `a > a_1`, and `W := sum_{[0, a)} X_j >= S/40`.

(iii) Let `c = c(a, L)`. By (6), `x_j <= 0.88` for `0 <= j <= c`, so `c < L`; and `x_j >= 0.79` for `c + 1 <= j <= L`, so `a <= c`. By (13), `X_j <= X_a - kappa r^2` for `c < j < L`, and `X_c <= X_a + C r^2/L^2` because `c >= a`. By (12) and monotonicity up to `O(r^2/L^2)`,

`a X_a - C r^2 <= W <= sum_{[c, L)} X_j + C r^2 <= (L - c)(X_a - kappa r^2) + C r^2`.

So `(L - c - a) X_a >= (L - c) kappa r^2 - C r^2`. Moreover `(L - c) C r^2 >= sum_{[c, L)} X_j >= S/40 - C r^2`, so `L - c >= K/C - C`. As `0 < X_a <= C r^2`, `q = L - a - c >= kappa K/C - C >= Q` if `K` is large enough. The Claim is proved.

**Step 5: the end.** Let `Q` be a large constant, to be fixed below, `L` large, and take `a`, `c`, `q` from the Claim, `b = L`. Let `i = min(a, c)`, `k = max(a, c)`. So `-C_2 <= i`, `1 <= k < L`, `L - k = q + i`. Let now `r = R(theta_2)`, so `T_*` and `r^2` are comparable.

*Case `beta = oo`.* The indices are fixed and `R -> 0`, so `Phi(theta) -> 0` as `theta -> oo`. By (8), `0 <= Phi(theta_2) <= C r^2`. By (9) and (11), `Phi(theta_2) = q T_* + O(r^2)`. So `q <= C`, a contradiction if `Q` is large.

*Case `beta < oo`.* Then `s_L(beta) = s*`. Let `Y_j = T_j(theta_2) - T_j(beta) > 0`. By (11), `Y_j = T_* - T_j(beta) + O(r^2/L^2)` for `|j| <= 2L`, so `Y_j` is non-decreasing up to such errors. By (10) and its symmetry,

(14) `sum_{[k, L)} Y_j = sum_{[0, i)} Y_j + O(r^2)`.

If `i < 0` the sum on the right is negative. The left side is at least `(q + i) Y_k - C r^2`, the right side at most `max(i, 0) Y_k + C r^2`. So `(q - C_2) Y_k <= C r^2`, and `Y_k <= C r^2/Q` if `Q >= 2 C_2`. Hence `T_k(beta) >= T_*/2` for large `Q` and `L`, so `R(beta)^2` and `r^2` are comparable, and `T_0(beta) - T_k(beta) <= C r^2/Q`. By (1), `s_k(beta) <= C Q^{-1/2}`. As `s_L(beta) = s*`, (3) gives, at `theta = beta`,

(15) `h_k <= R(beta) s_k(beta) + h_L/100 <= h_L/50`, if `Q` is large, because `h_L >= R(beta)/C`.

As `a <= k`, also `h_a <= h_L/50`. By (6) at `theta = beta`, `h_j >= 0.97 h_L` for `c + 1 <= j <= L`, `j >= 0`. So `k <= c` by (15), that is `k = c`, `i = a >= 1`; and for `k + 1 <= j <= L` the depth is at least `0.97 h_L`. By (3) and (1), `T_0(beta) - T_j(beta) >= kappa r^2` for these `j`, and `T_* >= T_0(beta)`; so `Y_j >= kappa r^2 - C r^2/L^2`. Now (14) gives

`(q + i - 1) kappa r^2 - C r^2 <= i Y_k + C r^2 <= C i r^2/Q + C r^2`.

If `Q` is so large that `C/Q <= kappa`, it follows that `(q - 1) kappa <= C`, so `q <= C`, a contradiction if `Q` is larger than this last constant.

So the assumption was wrong, and the coil contains a rectangle with angle `tau` and parameters `>= Theta`. QED.

**Remark.** Order of the choices: `eps`, `rho`, `s*`, `Theta_1`, then `C`, `kappa`, `C_2`, then `Q`, then `K`, then `L`. The moments `alpha < theta_2 < beta` depend on `L`.
