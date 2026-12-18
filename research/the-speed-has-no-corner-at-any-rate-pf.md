---
rg: 2
id: the-speed-has-no-corner-at-any-rate-pf
kind: route
title: "Proof: near each end of the cone the best path stays in a thin tube, two neighbouring tubes are independent and end at the same height, so the height is carried along both ends"
target: the-speed-has-no-corner-at-any-rate
requires: [any-update-order-obeys-the-path-formula-up-to-logs, neighbour-rules-have-diffusive-distances, blocked-jumps-beat-independent-exponential-gaps, edges-forget-their-start]
---

*17 December 2026. By an AI agent, by hand. Read line by line and found correct by an AI agent without a part in it; its small repairs are in. No person has checked it.*

**What we are least sure of.** Step 2, that the best path stays in the tube, and there the bound from below for all pieces at once.

## What is used

`L(y,s;x,t)` is the height at `x` at time `t` of the edge that starts at time `s` from the wedge `|· - y|`. All edges use the same rings.

* **Order.** For every edge `h` and all `x, y`: `h_t(x) <= h_s(y) + L(y,s;x,t)`.
* **Path formula** (`any-update-order-obeys-the-path-formula-up-to-logs`). Let `β = C (log T)^(3/2)`. Up to a tiny probability, for all `|x| <= CT` there is a *best start* `y` with `h_t(x) >= h_s(y) + L(y,s;x,t) - β`. In the same way `L` itself can be cut at a time in between, with the loss `β`.
* **Equilibria.** `e^w` is the equilibrium of slope `w`, independent of the rings after time 0. `E[e^w_T(x) - e^w_0(y)] = T v(w) + w(x-y)`. (By part 2 of `edges-forget-their-start` the steps of a straight edge tend to those of the equilibrium, so its mean growth rate does, too; and the average of this rate over time tends to `v(w)`.) For two slopes `w < w'` take them ordered: every step of `e^w` is at most that of `e^(w')`. (Start from independent steps, ordered in this way, and let the time go to infinity. By the same part each of the two tends to its equilibrium, so a subsequence of the pairs tends to an ordered pair. This is enough, since each `T` needs only one pair.)
* **From above** (`neighbour-rules-have-diffusive-distances`). Increments over `l` places, minus their mean, are of order `l^(1/2)`, with all moments, also for the maximum over an interval of length `l`. Heights at time `T`, minus their mean, are of order `T^(1/2)`, with all moments. (For a straight edge `s`: two heights at a distance `CT` are nearly independent, and their difference is of this order. For `e^w` compare with the straight edge `s` of slope `w` and `s_0(x) = e^w_0(x)`: by order `|e^w_T(x) - s_T(x)|` is at most the maximum of `|e^w_0 - s_0|` over the places within `CT` of `x`, up to a tiny probability.) All this is uniform for slopes in a compact set.
* **From below** (`blocked-jumps-beat-independent-exponential-gaps`). `E|e_0(y) - e_0(y') - u(y-y')| >= c |y-y'|^(1/2)` for large `|y-y'|`. (The variance is at least `c|y-y'|`, and the fourth moment is at most `C|y-y'|^2`.) The bound on the variance is proved there for the equilibrium that is reached from the evenly spaced start. Its distances are diffusive, by (8) in the proof of that page; and by part 2 of `edges-forget-their-start` there is only one equilibrium of this kind, so it is `e`.

"Likely" means: with a probability that is as close to 1 as we like, if the constants are chosen in the order named at the end of Step 2.

Let `v` have a corner at `u`: `r_- = v'(u+) < r_+ = v'(u-)`. (For the second statement of the claim let `r_- = r_+ = v'(u)`; Steps 1 and 2 are the same.) Put

`N(y,s;x,t) = L(y,s;x,t) - (t-s) v(u) - u(x-y)`.

Fix a place `x`, and let `y_0 = x + r_- T`.

## Step 1. For slopes a little above `u` the best start is close to `y_0`

Let `l = λ T^(-1/2)`, `λ >= 1` fixed. Take `e^(u+l)` and `e^(u+l/2)`, ordered. Call them `f` and `g`. Let `y_*` be the best start for `f` at `x`.

**Lemma 1.** *For `A >= 1` and `η > 0`: `y_0 - ηT <= y_* <= y_0 + A λ^(-2) T` with probability at least `1 - C/A - o(1)`, as `T -> ∞`.*

*Proof. The lower side.* Let `y = y_0 - ζT`, `ζ >= η`. Take a slope `u' > u` so close to `u` that `v(u') - v(u) >= (u'-u)(r_- - η/2)`. By order, used for a straight edge of slope `u'`, up to a tiny probability, for all these `y` at once,
`N(y,0;x,T) >= T(v(u') - v(u)) - (u'-u)(y-x) - T^(2/3) >= (u'-u) ζT/2 - T^(2/3)`.
A best start for `f` has `N(y,0;x,T) <= l|y-x| + O(λ T^(1/2))`, likely. So it is not such a `y`.

*The upper side.* `δ = f_0 - g_0` does not decrease from left to right, and its mean slope is `l/2`. By the path formula for `f` and by order for `g`, both with the start `y_*`,
`f_T(x) - g_T(x) >= δ(y_*) - β`. So `[f_T(x) - f_0(y_0)] - [g_T(x) - g_0(y_0)] >= δ(y_*) - δ(y_0) - β`.
The mean of the left side is `T( v(u+l) - v(u+l/2) - r_- l/2 )`. This is not positive, since `v'` is at most `r_-` on the right of `u`. Hence
`E[δ(y_*) - δ(y_0)] <= β + (tiny)`.
Let `κ = A λ^(-2)`. The increment of `δ` from `y_0` to `y_0 + κT` has the mean `(A/(2λ)) T^(1/2)`, and its fluctuation is at most `C (A^(1/2)/λ) T^(1/2)`. So it is at least half its mean, except with probability `C/A`. And `δ` is monotone. If `y_0 - ηT <= y_* < y_0`, then `δ(y_*) - δ(y_0)` loses at most the increment of `δ` over `ηT` places; its mean is `ηλT^(1/2)/2`. The case `y_* < y_0 - ηT` has the probability `o(1)`, by the lower side; so it costs at most `o(1) T^(1/2)`, by the second moment of `δ`. Together
`(A/(4λ)) T^(1/2) ( P(y_* >= y_0 + κT) - C/A ) <= β + ηλ T^(1/2) + o(1) T^(1/2)`.
The event on the left does not contain `η`. So here `η` may be taken as small as we like, depending on `A` and `λ`. ∎

## Step 2. The height is carried along the line

Let `H(x) = f_T(x) - f_0(y_0)` minus its mean.

**Lemma 2.** *For every `ε > 0`, if `λ` is large and then `T` is large: likely `|H(x)| <= ε T^(1/2)` and `N(y_*,0;x,T) <= ε T^(1/2)`.*

*Proof.* Let `J = [y_0 - ηT, y_0 + κT]`, `κ = Aλ^(-2)`.

*(i) `H` and `N`.* The mean of `f_T(x) - f_0(y_0)` is `T v(u) - u r_- T - τ`, with `τ = T( v(u) + r_- l - v(u+l) ) >= 0`. As `r_-` is the derivative on the right, `τ = o(T^(1/2))` for fixed `λ`. For `y` in `J` the number `f_0(y) - f_0(y_0) - u(y-y_0)` is at most `C(κ^(1/2) + λκ) T^(1/2) = C(A^(1/2) + A) λ^(-1) T^(1/2)`, likely and for all `y` in `J` at once. For large `λ` this is small. So by order, likely,
(1) `N(y,0;x,T) >= H(x) - (small) T^(1/2)` for all `y` in `J`,
and by the path formula and Lemma 1
(2) `N(y_*,0;x,T) <= H(x) + (small) T^(1/2)`, `y_*` in `J`.

*(ii) The tube.* Let `0 < d < 1`. Cut `[0,T]` into `k` equal pieces at the times `t_j`. By (2) and the path formula there is a chain `y_* = z_0, z_1, ..., z_k = x` with
`sum of N(z_j,t_j; z_(j+1),t_(j+1)) <= H(x) + (small) T^(1/2) + kβ`.
Let `e` be the equilibrium of slope `u`. By order each `N(z,t_j;z',t_(j+1))` is at least `e_(t_(j+1))(z') - e_(t_j)(z)` minus its mean, so likely at least `-C' T^(1/2)`, for all `z, z'` closer than `CT` and all `j` at once. And if `z - z' < r_- T/k - ηT/k`, it is at least `c(η,k) T`, as in the proof of the lower side of Lemma 1. As `H` is of order `T^(1/2)`, no piece is of this kind. So `z_j - z_(j+1) >= (r_- - η) T/k` for all `j`, and the sum of these differences is `y_* - x <= (r_- + κ) T`. Hence
`|z_j - x - r_-(T-t_j)| <= (κ + η) T` for all `j`.
So the chain stays in the tube of half-width `(κ+η)T` around the line from `y_0` to `x`.

*(iii) Two tubes.* Let `X(x)` be the minimum of `sum of N(z_j,t_j;z_(j+1),t_(j+1))` over all chains that end in `x`, start in `J` and stay in this tube. By (ii) `X(x) <= H(x) + (small) T^(1/2)`. By order the sum is at least `N(z_0,0;x,T)`, so by (1) `X(x) >= H(x) - (small) T^(1/2)`. Up to a tiny probability each piece depends only on the rings closer than `CT/k` to its start. Let `κ + η <= d/10` and `C/k <= d/10`. Then `X(x)` depends only on the rings closer than `dT/5` to the line. Let `x' = x + ceil(dT)`. Then `X(x)` and `X(x')` are independent, up to a tiny probability. And `H(x) - H(x')` is the difference of two increments of `f` over about `dT` places, minus their means; so it is of order `d^(1/2) T^(1/2)`.
So `X(x)` and `X(x')` are independent, and likely they differ by at most `(small) T^(1/2)`. Then there is a number `m` such that likely `|X(x) - m| <= (small) T^(1/2)`. So `H(x)` is likely close to `m`, too. As `E H = 0` and `E H^2 <= CT`, also `m` is small against `T^(1/2)`. This and (2) prove the lemma. ∎

*The order of the constants:* `ε`; then `A` large and `d` small; then `k`; then `λ` large; then `η` small; then `T` large.

## Step 3. The end

Let `e` be the equilibrium of slope `u`. By order, with the start `y_*` of Lemma 2,
`e_T(x) - e_0(y_0) - (mean) <= N(y_*,0;x,T) + [ e_0(y_*) - e_0(y_0) - u(y_*-y_0) ]`.
Likely the right side is at most `2ε T^(1/2)`, as `y_*` is in `J`. The left side has the mean 0 and a second moment of at most `CT`. So
(3) `E| e_T(x) - e_0(x + r_- T) - (mean) | <= C ε^(1/2) T^(1/2)`.
This is the second statement of the claim.

For the other end of the cone take the slopes `u-l` and `u-l/2` for `f` and `g`, and `y_0 = x + r_+ T`. The rule is not its own mirror image, because of the double moves; only the argument is mirrored, for the same rule. Now `δ = f_0 - g_0` does not increase from left to right. The mean in Lemma 1 is `T( v(u-l) - v(u-l/2) + r_+ l/2 )`; it is not positive, since `v'` is at least `r_+` on the left of `u`. The best start lies in `[y_0 - κT, y_0 + ηT]`, and the pieces that are too expensive in Step 2 are those with `z - z' > (r_+ + η) T/k`, by slopes `u' < u`. So
(4) `E| e_T(x) - e_0(x + r_+ T) - (mean) | <= C ε^(1/2) T^(1/2)`.
Together `E| e_0(x + r_+ T) - e_0(x + r_- T) - (mean) | <= 2C ε^(1/2) T^(1/2)`. But from below it is at least `c (r_+ - r_-)^(1/2) T^(1/2)`. For small `ε` this is false. So there is no corner. ∎

## The shape

`φ` is convex and `φ(s) = max of (us + v(u))`. If `φ` is linear with slope `u`, `-1 < u < 1`, on `[s_1,s_2]`, then `v(u') <= φ(s_i) - u's_i = v(u) - (u'-u)s_i` for all `u'` and both `i`. So `v` has a corner at `u`. And a concave function with a derivative everywhere has a continuous one. ∎
