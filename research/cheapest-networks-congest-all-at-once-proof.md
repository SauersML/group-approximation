---
rg: 2
id: cheapest-networks-congest-all-at-once-proof
kind: route
title: "Linear programming duality turns the served share of new demand into a statement about distances; prices are then one good choice of lengths"
target: cheapest-networks-congest-all-at-once
requires: []
---

Notation as in the claim. Write `x_+ = max(0, x)`, `c·ℓ = Σ c_e ℓ_e`, and

`V_t(ℓ) = c·ℓ / D + t E (1 - d_ℓ(p))_+`.

## 0. Duality

A flow is a choice of amounts `f_π >= 0` on paths `π`. We maximize `Σ f_π` under `Σ_(π through e) f_π <= c_e` and `Σ_(π joins p) f_π <= t M_p`. The dual problem has variables `ℓ_e >= 0` and `y_p >= 0`, with `ℓ(π) + y_p >= 1` for every path `π` joining `p`, and minimizes `c·ℓ + t Σ M_p y_p`. The best `y_p` is `(1 - d_ℓ(p))_+`. So

`D_1(t) / D = min_ℓ V_t(ℓ)`. **(1)**

The minimum is attained at one of finitely many vertices of the dual polyhedron, so `D_1` is concave and piecewise linear in `t`. If `ℓ` is optimal at `t`, then `D_1(s)/D <= V_s(ℓ) = D_1(t)/D + (s - t) E(1 - d_ℓ)_+` for all `s`. A vertex that is optimal at `t` and just after `t` gives equality for `s` slightly larger than `t`. Hence some optimal `ℓ` at `t` has

`r(t) = E(1 - d_ℓ(p))_+`. **(2)**

Complementary slackness: if `ℓ` is any optimal choice and `f` any optimal flow, then `ℓ_e > 0` implies that `f` fills `e`.

## 1. Item 1

Take `ℓ` from (2). It is zero on `E(t)`, by complementary slackness. If `p` is joined inside `E(t)`, then `d_ℓ(p) = 0` and `p` contributes `P(p)` to (2). This is the inequality. For uniform demand, a piece with `k` vertices contains a share `k(k-1)/(n(n-1))` of all pairs. So `(k-1)^2 <= k(k-1) <= r(t) n^2`.

## 2. Item 2

The networks can carry `t_0 M`, so `D_1(t) = t D` for `t <= t_0`, and by (1), for every `ℓ` and `t > t_0`,

`V_t(ℓ) = V_(t_0)(ℓ) + (t - t_0) E(1 - d_ℓ)_+ >= t_0 + (t - t_0) E(1 - d_ℓ)_+`. **(3)**

- *`r(t) -> 0` for all `t > t_0` is the same as `D_1(t)/D -> t_0` for all `t > t_0`.* Indeed `D_1(t)/D - t_0` is the integral of `r` from `t_0` to `t`. As `r` is at most 1 and does not increase, this integral is at least `(t - t_0) r(t)`, and it tends to 0 if `r` does.
- *Lengths as in the claim give the collapse.* For them `V_t(ℓ) -> t_0`, and `t_0 <= D_1(t)/D <= V_t(ℓ)`.
- *The collapse gives such lengths.* Let `ℓ` be optimal at `2 t_0`. Then `V_(2t_0)(ℓ) = D_1(2 t_0)/D -> t_0`. By (3), `E(1 - d_ℓ)_+ -> 0`, and so `c·ℓ/D -> t_0`.
- *All trips are equally long.* A flow that carries `t_0 M` uses volume at least `t_0 D E d_ℓ`, and at most `c·ℓ`. So `E d_ℓ <= 1 + o(1)`, and `E|d_ℓ - 1| = E(d_ℓ - 1) + 2 E(1 - d_ℓ)_+ -> 0`.

## 3. Item 3

**Prices as lengths.** A network that carries `t_0 M` has `κ·c >= t_0 D m`. The loads of cheapest routes give equality. Now let `κ·c <= (1 + ε) t_0 D m` with `ε -> 0`. For `0 < δ < 1` put `ℓ = κ / ((1-δ) m)`. Then

`c·ℓ / D <= t_0 (1+ε)/(1-δ)` and `E(1 - d_ℓ)_+ <= P(κ_p < (1-δ) m)`. **(4)**

If `κ_p/m -> 1` in probability, let `δ -> 0` slowly. This is the test of item 2; the first quantity cannot have a limit below `t_0`, by (3) with `t = t_0`.

**Improving a given network** (this part is due to the reader of the first version). Let `b` be the given capacities and `x` the cheapest addition, so `c = b + x`. The problem "minimize `κ·x` so that `b + x` carries `t_0 M`" is linear. Its dual is: maximize `t_0 D E d_ℓ(p) - b·ℓ` over `0 <= ℓ <= κ`. Let `ℓ*` be optimal. By complementary slackness, `x_e > 0` implies `ℓ*_e = κ_e`, so `κ·x = ℓ*·x`. The two optimal values agree, so `ℓ*·x = t_0 D m* - b·ℓ*` with `m* = E d_ℓ*(p)`, that is, `c·ℓ* = t_0 D m*`. If `x` is not zero, then `m* > 0`, because `m* = 0` would give `κ·x = -b·ℓ* <= 0`. Now put `ℓ = ℓ* / ((1-δ) m*)`. Then `c·ℓ/D = t_0/(1-δ)` and `E(1 - d_ℓ)_+ <= P(d_ℓ* < (1-δ) m*)`, and we finish as before. For `b = 0` one can take `ℓ* = κ`.

**Growing.** Let the network be cheapest for the demand `M(s)`, so that its price is `Σ κ_p M_p(s)`, and let demand grow to `M(s') >= M(s)`. Any network for `M(s')` costs at least `Σ κ_p M_p(s')`. Adding the loads of cheapest routes for `M(s') - M(s)` reaches this number without taking anything away. So the cheapest addition reaches it too, and the new network is cheapest for `M(s')`. If nothing has to be added, then `Σ κ_p M_p(s') = Σ κ_p M_p(s)`, and as all `κ_p > 0` the demand did not change.

**Random demand.** Now `M_p = 1`, `D = n(n-1)/2`, and pair `p` asks for `X_p(t)`. Since `κ_p/m >= 0` has mean 1 and tends to 1 in probability, `E|κ_p/m - 1| -> 0`.

*Upper bound for `t <= t_0`.* `D_1(t) <= Σ X_p(t) = (t + o(1)) D` in probability, since the variance of the sum is at most `v t D`.

*Upper bound for `t > t_0`.* Use (1) for the demand `X_p(t)`, with `ℓ` as in (4):

`D_1(t) <= κ·c / ((1-δ) m) + Σ_(κ_p < (1-δ) m) X_p(t)`.

The mean of the sum is `t D P(κ_p < (1-δ)m) = o(D)`. In the designed case `κ·c = t_0 D m`. In the grown case `κ·c = Σ κ_p X_p(t_0)`. This differs from `m Σ X_p(t_0)` by at most `m Σ |κ_p/m - 1| X_p(t_0)`, whose mean is `m t_0 D · o(1)`. And `Σ X_p(t_0) = (t_0 + o(1)) D` in probability, since its variance is at most `v t_0 D`. As `δ` is arbitrary, `D_1(t)/D <= t_0 + o(1)`.

*Lower bound, grown case.* At time `t <= t_0` everything is carried. For `t > t_0` the demand of time `t_0` can still be carried. Both give `D_1(t)/D >= min(t, t_0) - o(1)`.

*Lower bound, designed case.* A cheapest network is the load of a flow of `t_0 M` that uses only cheapest routes and fills all edges. So `c_e = t_0 N_e` with `N_e = Σ_p q_p(e)`, where `q_p(e) in [0,1]` is the probability that a random route of `p`, chosen as in this flow, uses `e`. Only edges with `N_e > 0` matter. Let `t < t_0`, and send `X_p(t)` along the same routes. The load `L_e` has mean `t N_e` and variance at most `v t Σ_p q_p(e)^2 <= v t N_e`. For a centred variable `Z` with variance `σ^2` and `a > 0` we have `E(Z - a)_+ <= σ^2/(4a)`, because `(z - a)_+ <= z^2/(4a)`. So

`E(L_e - c_e)_+ <= v t / (4 (t_0 - t))`.

Now take away, for each edge, as much flow through it as is too much. The total loss has mean at most `C · |edges| = o(n^2)`, with `C` depending on `t`, `t_0`, `v`. So `D_1(t)/D >= t - o(1)`. For `t >= t_0` use that `D_1` does not decrease.

*Spare edges before `t_0`, designed case.* Call `e` bad if `L_e >= c_e`. By Chebyshev, `P(e bad) <= v t N_e / ((t_0 - t) N_e)^2 = C / N_e`. The expected number of pairs whose random route meets a bad edge is at most `Σ_e N_e C / N_e <= C · |edges| = o(n^2)`; here the routes are chosen independently of the demands. After the removal of flow all good edges still have spare capacity. So a share `1 - o(1)` of all pairs is joined by spare edges. If the pieces have `k_1 >= k_2 >= ...` vertices, then `k_1/n >= Σ (k_i/n)^2 >= 1 - o(1)`.

*Spare edges after `t_0`.* Fix `t > t_0`, and let `ℓ` be optimal for the demand `X_p(t)`.

Designed case. Let `F(s)` be the largest service for the demand `s X_p(t)`, `0 < s <= 1`. This demand has mean `s t` and variance at most `v t`, so the bounds above hold for it too. For a fixed `s` with `t_0/t < s < 1`, both `F(s)/D` and `F(1)/D` tend to `t_0`. As in section 0, `Σ_p X_p(t) (1 - d_ℓ(p))_+` is at most the left slope of `F` at 1. By concavity this is at most `(F(1) - F(s))/(1-s) = o(D)`.

Grown case. The network carries `X_p(t_0)`, so `c·ℓ >= Σ X_p(t_0) min(1, d_ℓ(p))`. Hence

`D_1(t) = c·ℓ + Σ_p X_p(t) (1 - d_ℓ(p))_+ >= Σ_p X_p(t_0) + Σ_p (X_p(t) - X_p(t_0)) (1 - d_ℓ(p))_+`.

The left side and the first sum on the right are both `(t_0 + o(1)) D`. So the last sum is `o(D)` in probability.

In both cases there are independent variables `Z_p >= 0` with mean at least some `μ > 0` and second moment at most some `B`, such that `Σ_p Z_p (1 - d_ℓ(p))_+ = o(n^2)`. (Designed: `Z_p = X_p(t)`. Grown: `Z_p = X_p(t) - X_p(t_0)`.) By item 1 the sum of `Z_p` over the pairs inside any piece of `E(t)` is `o(n^2)`.

Put `Z'_p = min(Z_p, 2B/μ)`. Its mean is at least `μ - B/(2B/μ) = μ/2`. By Hoeffding's inequality, for one set `S` of at least `δ n` vertices, the sum of `Z'_p` over the pairs inside `S` is below `μ δ^2 n^2 / 16` with probability at most `e^(-b n^2)`, `b = b(δ, μ, B) > 0`. There are at most `2^n` sets. So with probability tending to 1 no piece has `δ n` vertices.

**The two examples.** *Giant component of `G(n, λ/n)`, prices 1.* The distance of two random vertices, divided by `log n`, tends to `1/log λ` in probability, and the diameter is `O(log n)` with probability tending to 1 (R. van der Hofstad, *Random Graphs and Complex Networks*, volume 2; for the diameter also D. Fernholz and V. Ramachandran, 2007). So `κ_p/m -> 1`. There are `O(n)` edges. *Complete graph, exponential prices of mean `n`.* By S. Janson, *One, two and three times log n/n for paths in a complete graph with random weights* (1999), the diameter is at most `4 log n` with probability tending to 1, and for a fixed pair `κ_p` has the law of `n Σ_(k<=L) T_k / (k(n-k))`, where the `T_k` are exponential of mean 1 and `L` is uniform on `1, ..., n-1`, all independent. Given `L`, the variance is bounded and the mean is `log n + log(L/(n-L)) + O(1)`. So `E|κ_p - log n| = O(1)`. An edge with positive capacity in a cheapest network has price at most the diameter, so there are `O(n log n)` of them. Averaging over all pairs, `E|κ_p - m| <= 2 E|κ_p - log n| = O(1)` in probability. In particular `κ_p/m -> 1`. With `ℓ = κ/m`, `D_1(t)/D <= t_0 + t E(1 - κ_p/m)_+ = t_0 + O(1/log n)`, and `r(t) <= (D_1(t)/D - t_0)/(t - t_0)`.

## 4. Item 4

`V_t` is convex in `ℓ`: `d_ℓ(p)` is a minimum of linear functions of `ℓ`, so `(1 - d_ℓ(p))_+` is convex. Averaging an optimal `ℓ` over the group therefore gives an optimal `ℓ` that is constant, `ℓ = λ`. The averaged cheapest routes load all edges equally, so the capacity is `t_0 D m / |edges|`, and

`D_1(t)/D = min_(λ >= 0) [ λ t_0 m + t E(1 - λ κ_p)_+ ]`.

At `λ = 0` the slope of the bracket is `t_0 m - t m < 0` for `t > t_0`. So the best `λ` is positive, and by complementary slackness every optimal flow fills every edge. The bracket is smallest at `λ = 1/a`, where `t E[κ_p; κ_p < a] <= t_0 m <= t E[κ_p; κ_p <= a]`. The formula for `r` is (2) at every `t` where `D_1` has a derivative.

*Cycle.* `κ_p` divided by the length tends to a uniform variable on `[0, ½]`. So `m = ¼`, `E[κ; κ <= a] = a^2`, `a = ½ √(t_0/t)`, and `r(t) = ∫_0^a 2(1 - x/a) dx = a`.

*Torus of dimension `d`.* `κ_p` divided by the side tends to a sum of `d` independent uniform variables on `[0, ½]`, with mean `d/4` and largest value `d/2`. The limit law has no atoms, so `a` and `r` depend continuously on `t > t_0`. For `t` decreasing to `t_0`, `a -> d/2` and `r -> 1 - (d/4)/(d/2) = ½`.

*Cube.* `κ_p = d/2 + (√d/2) Z_d` with `Z_d` tending to a normal variable `Z`, with all moments. Put `a = d/2 + (√d/2) q`. The equation for `a` tends to `Φ(q) = t_0/t`, and `r = (√d/2) E(q - Z_d)_+ / a`, so `√d r -> E(q - Z)_+ = q Φ(q) + φ(q)`.

## 5. Item 5

Now `c·ℓ / D = t_0 E ℓ(π)`, where `π` is the route of the random trip `(v, w)`. Take `ℓ` from (2), and put `h = E(1 - d_ℓ(p))_+ = r(t)`. The stop `u` cuts `π` into two parts, so

`E ℓ(π) >= E d_ℓ(v,u) + E d_ℓ(u,w) >= 2 - E(1 - d_ℓ(v,u))_+ - E(1 - d_ℓ(u,w))_+ >= 2 - 2(K h + η)`.

The last step integrates the assumption over the sets `A = {(1 - d_ℓ)_+ > s}`, `0 < s < 1`. If `u` is an end of the trip, then `d_ℓ = 0` there, and this event belongs to `η`. Since `t >= D_1(t)/D >= t_0 E ℓ(π)`, we get `2 - 2Kh - 2η <= t/t_0`.

*Tori and grids.* Send each trip along coordinate directions, in random order, to the midpoint (each coordinate halved and rounded) and then on. These are shortest paths. Given `v`, at most `3^d` ends `w` lead to the same midpoint `u`, and the same holds with `v` and `w` exchanged. So `K = 3^d` will do. The event `u in {v, w}` has probability `η -> 0`.

*Line.* Let `n` be even. The edge `i` between the first `i` vertices and the others is crossed by a share `s_i = i(n-i) / (n(n-1)/2)` of all pairs, and `c_i = t_0 D s_i`. So `V_(t_0)(ℓ) = t_0 E[d_ℓ + (1 - d_ℓ)_+]`, which is `t_0` exactly if no distance is above 1, that is, if the total length is at most 1. Just after `t_0` the optimal `ℓ` are those among these with the smallest `E(1 - d_ℓ) = 1 - Σ ℓ_i s_i`. There is only one: length 1 on the middle edge, where `s_i` is largest. So `r(t) = 1 - n/(2(n-1)) = (n-2)/(2(n-1))`. By strict complementary slackness some optimal flow leaves room on all other edges.

*Highways.* A pair is typical if neither end lies on a highway and the ends lie in different blocks. All but a share `O(1/s + (s/k)^2)` of the pairs are typical. A route of a typical pair must enter a highway and leave one, at price 1 each. There is a route of price `2 + O(1/k)`: straight to a highway, along highways, and straight to the end. All prices of routes are at most `2 + O(1/k)`. So `m -> 2` and `κ_p/m -> 1` in probability.

## 6. Item 6

Let `X_e` be the demand of the pair `e` at time `t`, `O_e = (X_e - c)_+`, `S_e = (c - X_e)_+`, `N = n(n-1)/2`; and let `O`, `S` have the same laws. `E O` increases with `t`, `E S` decreases. At `t = 0` we have `E O = 0 < ½ E S`. At `t = c` we have `E O = E S > ½ E S`. So `t_c` exists, is unique, and is below `c`. Since `t - c = E O - E S`, we have `t <= c - ½ E S` exactly when `t <= t_c`.

**Upper bound.** `ℓ = 0` gives `D_1 <= Σ X_e`. Let `ℓ_e = 1` if `X_e >= c`, and `ℓ_e = ½` otherwise. Every path with at least two edges has length at least 1, so `d_ℓ(e) = ℓ_e`. The value is `Σ_(X_e >= c) c + Σ_(X_e < c) (c + X_e)/2 = Σ_e (c - S_e/2)`. The law of large numbers gives both bounds.

**Lower bound.** Serve `min(X_e, c)` on the edge `e` itself. For `e = {v,w}` with `O_e > 0` send a part `θ O_e` of the rest over all paths `v, u, w`, in shares proportional to `S_(vu) S_(uw)`. Let `A_(vw) = Σ_u S_(vu) S_(uw)`. The detours put on the edge `{v,u}` the load

`θ S_(vu) [ Σ_w O_(vw) S_(uw) / A_(vw) + Σ_w O_(uw) S_(vw) / A_(uw) ]`.

All sums have about `n` independent terms, and these have exponential moments. So with probability tending to 1, for all pairs at once, `A = (1 + o(1)) n (E S)^2` and the two inner sums are `(1 + o(1)) n E O E S`. The load is `S_(vu) · 2θ E O / E S · (1 + o(1))`.

- `t < t_c`: take `θ = 1`. As `2 E O < E S`, everything is served, and every edge with `X_e < c` keeps spare capacity. These edges form a random graph with a fixed edge probability `P(X_t < c) > 0`. It is connected with probability tending to 1.
- `t > t_c`: take `θ = (1 - ε) E S / (2 E O) < 1`. This serves `Σ min(X_e, c) + θ Σ O_e = (c - E S + (1-ε) ½ E S + o(1)) N`. As `ε` is arbitrary, it meets the upper bound.

At `t = t_c` use monotonicity in `t`. For whole `c`, adding one to `X` lowers `(c - X)_+` by 1 if `X < c`, and does nothing otherwise. So `(d/dt) E(c - X_t)_+ = -P(X_t < c)`, and the slope of `c - ½ E(c - X_t)_+` is `½ P(X_t < c)`.

**Pieces for `t > t_c`.** Fix `δ > 0`. Let `Q` be a piece of `E(t)` with at least `δ n` vertices, and let `ℓ` be optimal. Replace `ℓ_(vw)` by `d_ℓ(v,w)`. No length grows and no distance changes, so the new `ℓ` is optimal too, and it is zero on all edges inside `Q`. Raise the capacity of all edges inside `Q` by `η = ½ (1 - E S/(2 E O)) > 0`. The value of this `ℓ` does not change, so `D_1` does not grow. On the other hand, take the flow of the lower bound. Each edge inside `Q` with `X_e >= c + 1` can serve `η` more directly, because `c + θ O_e + η <= c + O_e`. The flow of the lower bound misses `D_1` by at most `ε' n^2`, where `ε'` is as small as we like. So at most `ε' n^2 / η` edges inside `Q` have `X_e >= c + 1`. But by Chernoff's bound and at most `2^n` choices, with probability tending to 1 every set of `δ n` vertices contains at least `b δ^2 n^2` such edges, with `b = b(t, c) > 0`. For small `ε'` this is a contradiction.

**Numbers.** For `c = 1` the equation is `t - 1 + e^(-t) = ½ e^(-t)`, so `t = 1 - ½ e^(-t)`, `t_c = 0.768`, and `½ e^(-t_c) = 0.232`. For large `c` put `t = c - x √c`. Then `O/√c` and `S/√c` tend to `(Z - x)_+` and `(x - Z)_+`, with means `φ(x) - x Φ(-x)` and `x Φ(x) + φ(x)`. The equation becomes `φ(x) = x (2 - Φ(x))`, so `x = 0.2760`, and the slope just after `t_c` tends to `½ Φ(x) = 0.304`. At `t = c + s √c` the slope tends to `½ P(Z < -s)`.
