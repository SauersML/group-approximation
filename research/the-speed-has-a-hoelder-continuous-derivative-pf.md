---
rg: 2
id: the-speed-has-a-hoelder-continuous-derivative-pf
kind: route
title: "Proof: take the scale at which the power fails worst; there the bend looks like a corner on a long range of scales, and the height would be carried along two lines"
target: the-speed-has-a-hoelder-continuous-derivative
requires: [the-speed-has-no-corner-at-any-rate, shrinking-edges-have-tails-without-loss-at-every-slope, any-update-order-obeys-the-path-formula-up-to-logs, neighbour-rules-have-diffusive-distances, blocked-jumps-beat-independent-exponential-gaps, edges-forget-their-start]
---

*17 December 2026. By an AI agent, by hand. An earlier version was read line by line by two other AI agents, each on their own: correct, given the pages it quotes. What they asked for is written in, and the text was put together anew after that. One of them then read this text line by line: correct, with one definition to change (what "tiny" means). That is done, and four half sentences are added. No person has checked it.*

**What we are least sure of.** Step 2, where the mean of a loss is needed also on unlikely events.

## What is used

All edges use the same rings. `L(y;x)` is the height at `x` at time `T` of the edge that starts at time 0 from the wedge `|· - y|`. A probability is "tiny" if it is at most `CT^(-10)`. That is enough: it only meets second moments of size at most `CT²`.

* **Order.** `h_T(x) <= h_0(y) + L(y;x)` for every edge `h` and all `x`, `y`.
* **Path formula.** Let `β = C (log T)^(3/2)`. For a given edge `h` and place `x` there is, up to a tiny probability, a *best start* `y_*` within `CT` of `x` with `h_T(x) >= h_0(y_*) + L(y_*;x) - β`.
* **Equilibria.** For each slope there is one, and two slopes can be ordered step by step. In equilibrium of slope `w` the mean of `h_T(x) - h_0(y)` is `Tv(w) + w(x-y)`.
* **Rows.** In equilibrium, and for straight starts, increments over `n` places, minus their mean, are larger than `r` with probability at most `C exp(-cr²/n)`; the same for the largest one within a stretch of `n` places. In equilibrium their mean absolute value is at least `c n^(1/2)`. Uniform for slopes in a compact set.
* **[T]**, `shrinking-edges-have-tails-without-loss-at-every-slope`, part 1 with `m = 2`. Let `μ_w(a) = v'(w-a) - v'(w+a)`, and let `ω` be a function on `(0,δ]` that does not decrease, with `ω >= μ_w`, `ω(ka) <= k²ω(a)` for `k >= 1`, and `ω(δ) >= 1`. If `T a ω(a) <= r`, then for equilibrium and for straight starts of slope `w` the height on the line of speed `v'(w)` moves in the time `T` by its mean, up to `r`, except with probability `A exp(-αra)`. **`A` and `α` depend on neither `w` nor `ω`.** So one may choose `ω` for one slope and one `T`.

## Step 0. The scale where the power fails worst

Fix numbers in this order: `ε`, small; `B = 1/ε`; `Λ`, large; `δ' = Λ^(-2/5)` and `δ''` with `δ''³ <= cεΛ^(-2)`; `K`, large; `η`, small, at most `δ'²` and `δ''²`; and `γ = log(1+η)/log K`, so `K^γ = 1+η`. *We show that the theorem holds with this `γ`, if `ε` was small enough.*

Let `H` be an interval, as we may, inside an open interval `H_1`, and the closure of `H_1` inside `(-1,1)`. Let `d(w)` be the distance of `w` from the ends of `H_1`, `d <= 1`. In [T] take one `δ` for all slopes in `H_1` that belongs to a still larger compact set; so `A`, `α` are the same up to the ends of `H_1`.

Suppose that `μ_w(a) (d(w)/a)^γ` is not bounded for `w` in `H_1`, `0 < a <= d(w)/2`. (If it is bounded, the theorem follows, as `d` has a positive minimum on `H`; for large `a` it is trivial.) For a large number `n` take, among all pairs `(w,a)` where it is at least `n`, one with the largest `a/d(w)`. *There is one:* `v'` is continuous; and along a sequence of such pairs with `d(w) -> 0` and `a/d(w)` bounded from below `μ_w(a)` would go to 0. Call it `(u,a_*)`, let `ρ = a_*/d(u)` and `Δ = μ_u(a_*)`. As `v'` is bounded, `ρ -> 0` for `n -> ∞`, and then `Δ = nρ^γ >= a_*^γ`. For all other pairs with a larger quotient the bound `n` holds. So

(1) `μ_w(a) <= 2(a/a_*)^γ Δ`, *for* `|w-u| <= Ka_*`, `2a_* <= a <= d(w)/2`; *and for `w = u`, `a >= a_*`, without the factor 2.*

(The ratio `d(w)/d(u)` is close to 1, as `Kρ -> 0`.) For `a > d(w)/2` we only know that `μ_w(a)` is bounded. That will be enough, since

(2) `(d(u)/a_*)² Δ/K = nρ^(γ-2)/K -> ∞`.

**The corner.** Let `r_- = v'(u+a_*)`, `r_+ = v'(u-a_*)`; so `r_+ - r_- = Δ`. By (1) `μ_u(a) <= (1+η)Δ` for `a_* <= a <= Ka_*`. Hence, as `v'` falls,

(3) `r_- - ηΔ <= v'(u+s) <= r_-` *for* `a_* <= s <= Ka_*`, *and on the left `r_+ <= v'(u-s) <= r_+ + ηΔ`.*

**Units.** `l = K^(1/2)a_*`, `L = Λ²/l²`, `T = L/Δ`. So the time `T` turns the difference `Δ` of directions into the distance `L`, and `l = ΛL^(-1/2)`. As `Δ >= a_*^γ`, `T` is at most a power of `L`, and `β <= εL^(1/2)` for large `n`. "Small" means at most `CεL^(1/2)`, "likely" with probability at least `1 - Cε`; the constants `C`, `c`, `C_0` in Steps 1 to 5 don't depend on `ε`, `Λ`, `K`, `η`; `C_1` and `C_ε` may depend on `ε`, which is chosen first.

Fix a place `x`, and let `y_0 = x + r_-T`. Let `N(y) = L(y;x) - Tv(u) - u(x-y)`.

## Step 1. The equilibrium `f` of slope `u+l` is carried along `r_-`

Let `w = u+l`. For `a <= l-a_*` the interval `[w-a,w+a]` lies in `[u+a_*,u+Ka_*]`, so `μ_w(a) <= ηΔ` by (3). For `l/2 <= a <= d(w)/2` by (1) `μ_w(a) <= 2(a/l)^γ K^(γ/2) Δ <= C_0(a/l)²Δ`, and for larger `a` by (2). *(With `s` in place of `l`, in Step 2, (2) is used with `K^(3/2)` in place of `K`; that is the same, as `K` is fixed.)* So in [T]

`ω(a) = max(ηΔ, C_0(a/l)²Δ)`

is allowed; `ω(δ) >= 1` by (2). Take `a = δ'l`. As `η <= δ'²`, `ω(a) = C_0δ'²Δ`, and since `lL = ΛL^(1/2)`

`r = Taω(a) = C_0δ'³ΛL^(1/2) = C_0Λ^(-1/5)L^(1/2)`, `ra = C_0δ'⁴Λ² = C_0Λ^(2/5)`.

So on its own line `f` moves by its mean, up to something small, likely. Its own line and that of speed `r_-` are at most `ηΔT = ηL` apart; this costs `C(ηL)^(1/2)`. Hence `G = f_T(x) - f_0(y_0) - (mean)` is small, likely.

## Step 2. The best start `y_*` of `f` is near `y_0`

**Not far to the left.** Let `y = y_0 - ζL`, `ζ > 0`, and `s = K^(1/4)l`. As in Step 1, with `s` in place of `l` and the tilt `δ''s`: a straight edge of slope `u+s` rises by its mean up to `r'' = C_0δ''³sL`, except with probability `A exp(-αC_0δ''⁴K^(1/2)Λ²)`. By order one such edge gives for **all** `y` at once `L(y;x) >= (u+s)(x-y) + Tv(u+s) - r'' - C`. By (3) `T(v(u+s)-v(u)) >= sr_-T - ηsL`. So

(4) `N(y) >= ζsL - ηsL - r'' - C`.

For the best start, by the path formula and `Tv(u+l) - Tv(u) <= lr_-T + Ta_*Δ`,

(5) `N(y_*) <= G + β + K^(-1/2)ΛL^(1/2) - l(y_*-y_0) - D`, `D = f_0(y_*) - f_0(y_0) - (u+l)(y_*-y_0)`.

(`v'(u+s') <= r_- + Δ` for `s' < a_*`, and `Ta_*Δ = a_*L = K^(-1/2)ΛL^(1/2)`.) Over `ζL` places `|D|` is of order `(ζL)^(1/2)`. As `sL = K^(1/4)ΛL^(1/2)` and `s >= 2l`, (4) and (5) give, likely, `ζ <= ζ_0 = C_1(η + δ''³ + K^(-1/4)Λ^(-1))`. By the choice of the numbers `ζ_0 <= εΛ^(-2)`.

*With tails.* Let `ζ >= ζ_0`. That `y_*` lies between `y_0 - 2ζL` and `y_0 - ζL` needs a deviation of at least `cζsL` in one of three places: the straight edge, `G`, or the increments of `f_0` over `2ζL` places. (`G` contains the way from one line to the other, over `ηL` places; its exponent is at least `cK^(1/2)Λ²ζ`, as `ζ >= C_1η`.) [T] holds with the same tilt for every larger `r`. So the probability is at most `C exp(-cζ/ζ_0)`, up to a tiny one: the exponents are at least `cδ''K^(1/2)Λ²ζ`, `cδ'K^(1/4)Λ²ζ` and `cK^(1/2)Λ²ζ`, and `1/ζ_0 <= K^(1/4)Λ/C_1`.

**Not far to the right.** Let `g` be the equilibrium of slope `u+l/2`, ordered with `f`, so that `δ_f = f_0 - g_0` does not decrease from left to right. The path formula for `f` and order for `g`, both with the start `y_*`, give `δ_f(y_*) <= f_T(x) - g_T(x) + β`. Take means; `f` and `g` are in equilibrium, so by (3)

(6) `E[δ_f(y_*) - δ_f(y_0)] <= β + o(1) + T( v(u+l) - v(u+l/2) - r_-l/2 ) <= β + o(1)`.

*What is lost on the left, in the mean.* If `y_0 - ζ_0L <= y_* < y_0`, at most the increment of `δ_f` over `ζ_0L` places; its mean is `ζ_0ΛL^(1/2)/2`. If `y_*` lies between `y_0 - 2ζL` and `y_0 - ζL`, `ζ >= ζ_0`, at most the increment over `2ζL` places, whose second moment is at most `C((ζΛ)² + ζ)L`. By Cauchy and Schwarz with the tails above, the sum over `ζ = 2^iζ_0` is at most `C(ζ_0Λ + ζ_0^(1/2))L^(1/2)`. So all together at most `Cε^(1/2)Λ^(-1)L^(1/2)`.
*What is gained on the right.* Over `BΛ^(-2)L` places `δ_f` grows by `(B/2Λ)L^(1/2)` in the mean, with a fluctuation of `C(B^(1/2)/Λ)L^(1/2)`. So it grows by at least `(B/4Λ)L^(1/2)`, except with probability `C/B`; and `δ_f` is monotone. With (6), and `β <= ε^(1/2)Λ^(-1)L^(1/2)` for large `n`,

`P( y_* >= y_0 + BΛ^(-2)L ) <= C/B + Cε^(1/2)/B <= Cε`.

So `y_*` is likely in `J = [y_0 - ζ_0L, y_0 + BΛ^(-2)L]`.

## Step 3. The value of the best start is small

For `y_*` in `J` look at (5). `G` and `β` are small. `K^(-1/2)Λ` is at most `ε`. `-l(y_*-y_0) <= lζ_0L = ζ_0ΛL^(1/2)` is small. `|D|` is likely at most `C_ε(B^(1/2)/Λ)L^(1/2)`, for all places of `J` at once; this is small, as `Λ` is chosen after `B` and `ε`. So `N(y_*)` is likely at most small.

## Step 4. So the equilibrium `X` of slope `u` is carried along `r_-`, too

Let `X` have a start that is independent of the rings and of `f_0`, `g_0`. By order, with the start `y_*`,

`X_T(x) - X_0(y_0) - (mean) <= N(y_*) + X_0(y_*) - X_0(y_0) - u(y_*-y_0)`.

`y_*` is independent of `X_0` and likely in `J`; so the right side is likely at most small. The left side has mean 0, so its mean absolute value is twice the mean of its positive part. *Its second moment is at most `CL`:* use [T] at the slope `u` with `a = zL^(-1/2)`, `z >= 1`, and `ω(a) = C max(1,a²L)Δ`. This is allowed by (1) and (2), as `L^(-1/2) = K^(1/2)a_*/Λ >= a_*`. It gives `r = Cz³L^(1/2)` with `ra = Cz⁴`; for `a > δ` take the tilt `δ`. And the lines of speed `v'(u)` and `r_-` are at most `L` apart. Hence

(7) `E| X_T(x) - X_0(x + r_-T) - (mean) | <= Cε^(1/2)L^(1/2)`.

## Step 5. The end

In the mirror image, with slopes `u-l`, `u-l/2`, `u-s` and the line of speed `r_+`, the same argument gives (7) with `r_+` in place of `r_-`. *(The rule is not its own mirror image, because of the double moves. Only the argument is mirrored, for the same rule.)* Subtract:

`E| X_0(x + r_+T) - X_0(x + r_-T) - (mean) | <= 2Cε^(1/2)L^(1/2)`.

But the two places are `(r_+ - r_-)T = L` apart, up to rounding. So this is at least `cL^(1/2)`. For small `ε` that is false. ∎

## The corollary

[T] with `ω(a) = Ca^γ`: this is at least `μ_u(a)` by the theorem, used for a slightly larger compact set, and `ω(δ) >= 1` for large `C`. For `r = zT^(1/(2+γ)) <= T` take the tilt `a = c(r/T)^(1/(1+γ))`; then `Taω(a) <= r`, and `ra = cz^((2+γ)/(1+γ))`. For `r > T` take a fixed small tilt. Integrate for the variance. ∎

## Is there a circle?

No. The theorem supposes nothing about the size of the bend. (1) is not an assumption: it says that the chosen scale is the worst one, and it is used for scales above `a_*` only. [T], the path formula and the two bounds for rows hold at every slope, whatever the bend is.
