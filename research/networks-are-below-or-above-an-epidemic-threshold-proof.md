---
rg: 2
id: networks-are-below-or-above-an-epidemic-threshold-proof
kind: route
title: "A large outbreak survives any bounded time, so being large is the same event on all days; far apart days are independent, so this event has probability 0 or 1"
target: networks-are-below-or-above-an-epidemic-threshold
requires: []
---

**Idea.** Let `n -> ∞` first and look at the infected share as a process in time. If it is positive now, it is positive one unit of time later, because recoveries of different vertices are independent and a law of large numbers holds. So the event "the share is positive" can only grow in time. By stationarity it does not grow, so it is the same event at all times. But the process far in the future is almost independent of the process now. Hence the event is independent of itself.

## 1. Setting

We prove Theorem 2 first. For integers `s` and `T ≥ 1` let `Y_n^s(ε,T)` be the infected share at time `s` if all vertices are healthy at time `s - T`. All these numbers are built from the same noise. Then:

- **(a)** The process `s -> Y_n^s(ε,T)` is stationary, and `Y_n^s(ε,T)` has the law of `Y_n(ε,T)`.
- **(b)** `Y_n^s(ε,T)` depends only on the noise in the time window `(s-T, s]`.
- **(c)** `Y_n^s(ε,T)` is increasing in `ε`. It is increasing in `T`: at time `s - T` the process that started earlier has a state `≥ 0`, and monotonicity keeps the order.

**Lemma 1 (a large share survives one unit of time).** For every `m` there are events `G_n` with `P(G_n) -> 1` on which

`Y_n^(s+1)(ε,T+1) ≥ e^(-m) (Y_n^s(ε,T) - τ_n(m)) - n^(-1/3)`, where `τ_n(m) = (1/n) #{v : μ_v > m}`.

*Proof.* Both sides start healthy at the same time `s - T`. Let `A` be the set of infected vertices at time `s`. Given `A`, the noise in `(s,s+1]` is fresh. Each `v` in `A` with `μ_v ≤ m` stays infected up to time `s+1` with probability at least `e^(-m)`, independently of the others. So the number of infected vertices at time `s+1` is at least a sum `N` of independent indicators with mean at least `e^(-m)(|A| - n τ_n(m))` and variance at most `n`. By Chebyshev's inequality `N/n` is below its mean minus `n^(-1/3)` with probability at most `n^(-1/3)`. ∎

## 2. The limit

The family `(Y_n^s(ε,T))`, with `s` in `Z`, `T` in `N` and `ε` in `{1, 1/2, 1/3, ...}`, is a random point in a countable product of intervals `[0,1]`. This space is compact and metrizable. So a subsequence converges in law to a family `(Y^s(ε,T))`. Pass to it. Facts (a) and (c) hold in the limit, and by (b)

- **(b')** `Y^0(ε,T)` and `Y^S(ε,T)` are independent if `S ≥ T`.

Put `τ(m) = limsup_n τ_n(m)`. By (T), `τ(m) -> 0`. Lemma 1 gives, almost surely for all `m`,

`Y^(s+1)(ε,T+1) ≥ e^(-m) (Y^s(ε,T) - τ(m))`.

By (c) we may define `Y^s(ε) = lim_(T->∞) Y^s(ε,T)`, an increasing limit, and `Y^s = lim_(ε->0) Y^s(ε)`, a decreasing limit. In the last inequality let `T -> ∞`, then `ε -> 0`:

`Y^(s+1) ≥ e^(-m) (Y^s - τ(m))` for all `m`. **(1)**

The process `(Y^s)` is stationary.

## 3. Zero or one

**Lemma 2.** `P(Y^0 > 0)` is 0 or 1.

*Proof.* *The event does not depend on time.* If `Y^s > 0`, choose `m` with `τ(m) < Y^s`. By (1), `Y^(s+1) > 0`. So `{Y^s > 0}` is contained in `{Y^(s+1) > 0}`, up to an event of probability 0. Both have the same probability by stationarity. So they are equal up to probability 0, and `{Y^0 > 0} = {Y^S > 0}` for all `S ≥ 1`.

*Far apart times are almost independent.* Let `f` and `g` be continuous functions on `[0,1]`. Then

`E f(Y^0) g(Y^S) -> E f(Y^0) · E g(Y^0)` as `S -> ∞`. **(2)**

Indeed, let `κ > 0`. Choose `ε` and then `T` such that `E |f(Y^0) - f(Y^0(ε,T))| ≤ κ`, and the same for `g`. By stationarity the same bounds hold at time `S`. For `S ≥ T` use (b').

*Conclusion.* Let `f_N(x) = min(1, Nx)` and `g_N(x) = max(0, 1 - Nx)`. As `f_N(0) = 0`,

`E f_N(Y^0) g_N(Y^S) ≤ E[g_N(Y^S); Y^0 > 0] = E[g_N(Y^S); Y^S > 0] = E[g_N(Y^0); Y^0 > 0]`.

Let `S -> ∞`. By (2), `E f_N(Y^0) · E g_N(Y^0) ≤ E[g_N(Y^0); Y^0 > 0]`. Let `N -> ∞`. The left side tends to `P(Y^0 > 0) · P(Y^0 = 0)`, the right side to 0. ∎

## 4. Proof of Theorem 2

**If `Y^0 = 0` almost surely, the subsequence is small.** Let `δ > 0`. As `E Y^0(ε) -> 0`, there is `ε` with `E Y^0(ε) ≤ δ`. Then `lim_n E Y_n(ε,T) = E Y^0(ε,T) ≤ E Y^0(ε) ≤ δ` for all integers `T`. Since `E Y_n(ε,T)` increases with `T`, this holds for all `T`.

**If `Y^0 > 0` almost surely, the subsequence is large.** Let `η > 0`. Choose `δ` with `P(Y^0 ≤ δ) ≤ η/2`. Let `ε = 1/i`. As `Y^0(ε) ≥ Y^0`, also `P(Y^0(ε) ≤ δ) ≤ η/2`. The events `{Y^0(ε,T) ≤ δ}` decrease with `T` to `{Y^0(ε) ≤ δ}`, so there is `T_0` with `P(Y^0(ε,T_0) ≤ δ) ≤ η`. The interval `[0,δ]` is closed, so `limsup_n P(Y_n(ε,T_0) ≤ δ) ≤ η`. By monotonicity this holds for all `T ≥ T_0` and, with a suitable `T_0`, for all `ε > 0`.

A subsequence cannot be both small and large. By Lemma 2 one of the two cases occurs. ∎

## 5. Aldous's model

**It is a monotone epidemic.** Put a Poisson process of recovery marks of rate `μ_v` on each vertex `v`, a Poisson process of arrows from `y` to `v` of rate `θ w_(yv)` for each pair, and a Poisson process of outside infections of rate `ε` on each vertex. For different `ε` and different `θ` take thinnings of the same processes. An infected vertex stays infected during one unit of time if it has no recovery mark, which has probability `e^(-μ_v)`.

**The stationary state.** Let `Y_n^s(ε,∞)` be the share at time `s` of the process that has run since time `-∞`. It is the limit of `Y_n^s(ε,T)` for `T -> ∞`. For `ε > 0` the chain is irreducible on a finite set, so the limit is the stationary law, and `Y_n^s(ε,∞)` has the law of `X_(θ,ε)/n`.

**Lemma 3.** `0 ≤ E Y_n^0(ε,∞) - E Y_n^0(ε,T) ≤ e^(-εT)` for all `n`.

*Proof.* Let `C` be the set of all points `(y,r)` with `-T < r ≤ 0` from which a path of arrows without recovery marks leads to `(v,0)`. Vertex `v` is infected at time 0 in the long process and not in the short one only if some such path begins at time `-T`, and there is no outside infection in `C`. In this case `C` has total length at least `T`. The set `C` depends on arrows and recovery marks only, so the probability is at most `e^(-εT)`. ∎

By Lemma 3 the limit `T -> ∞` may be taken before `n -> ∞`: along the subsequence of section 2, `Y_n^0(ε,∞)` converges in law to `Y^0(ε)`, and `E Y_n^0(ε,∞) -> E Y^0(ε)`.

## 6. Proof of Theorem 1

Let `D` be a countable dense set in `(0,∞)`. In section 2 take the families for all `θ` in `D` together. This gives one subsequence that serves all `θ` in `D`, and limits `Y_θ`, increasing in `θ`. Each `θ` in `D` is of one of the two kinds: `Y_θ = 0` almost surely or `Y_θ > 0` almost surely. Let `θ_c` be the supremum of the `θ` in `D` of the first kind (0 if there is none).

Let `g_n(θ,ε) = E X_(θ,ε)/n`, increasing in both variables. For `θ` in `D`,

`lim_n g_n(θ,1/i) = E Y_θ(1/i)` for each `i`, and `lim_i E Y_θ(1/i) = E Y_θ`. **(3)**

By a diagonal choice there is `ε*_n -> 0`, for all `θ` in `D` together, such that `g_n(θ,ε*_n) -> E Y_θ` for every `θ` in `D`. (Number the elements of `D`. Let `ε*_n = 1/i(n)`, where `i(n)` grows so slowly that the error in the first limit of (3), for `i = i(n)` and the first `i(n)` elements of `D`, is at most `1/i(n)`.) Now let `ε_n -> 0` with `ε_n ≥ ε*_n`. For each fixed `i` and large `n` we have `g_n(θ,ε*_n) ≤ g_n(θ,ε_n) ≤ g_n(θ,1/i)`. So `g_n(θ,ε_n) -> E Y_θ`, and in the common construction

`limsup_n E |X_(θ,1/i) - X_(θ,ε_n)|/n = E Y_θ(1/i) - E Y_θ`, which tends to 0 as `i -> ∞`.

Hence `X_(θ,ε_n)/n` converges in law to `Y_θ` for every `θ` in `D`. If `Y_θ = 0`, this is convergence to 0 in probability. If `Y_θ > 0` almost surely, then `limsup_n P(X_(θ,ε_n)/n ≤ δ) ≤ P(Y_θ ≤ δ) -> 0` as `δ -> 0`.

For a `θ < θ_c` that is not in `D`, compare with an element of `D` in `(θ,θ_c)` of the first kind. For `θ > θ_c` compare with an element of `D` in `(θ_c,θ)`; it is of the second kind.

At a point `θ_*` where `X/n -> 0`, all smaller `θ` are of the first kind, and there is no element of the second kind below `θ_*`; so `θ_* ≤ θ_c`. In the same way `θ_c ≤ θ^*`. ∎

**Time windows.** Let `θ > θ_c`, let `h` be a positive integer, and let `Z_t = X_t/n` be the share at time `t` in the stationary process with `ε_n`. Each vertex that is infected at time `s` and has no recovery mark in `(s,s+1]` is infected during all of `[s,s+1]`. So the proof of Lemma 1 gives, for each `m`, with probability tending to 1 for all `s = 0, ..., h-1`,

`min_(s ≤ t ≤ s+1) Z_t ≥ e^(-m) (Z_s - τ_n(m)) - n^(-1/3)`.

Let `η > 0`. As `Z_s >> 0` and `(Z_s)` is stationary, there is `δ > 0` with `limsup_n P(Z_s ≤ δ) ≤ η/h` for each `s`. Choose `m` with `τ(m) < δ/2`. Then `limsup_n P(min_(0 ≤ t ≤ h) Z_t ≤ e^(-m) δ/4) ≤ η`. ∎

**The whole sequence.** Suppose that `g_n(θ,1/i)` converges for all `θ` in `D` and all `i`. By (3) every subsequence has a further subsequence with the same numbers `E Y_θ`. These decide the kind of `θ`. So `θ_c` is the same for all of them, and `ε*_n` can be chosen for the whole sequence. If one of the two claims failed along the whole sequence, it would fail along some subsequence and all its further subsequences, which contradicts what was just proved. ∎

## 7. Proof of Corollary 3

Let `Q` be the set of rational points of the box. Choose one subsequence that serves all points of `Q`. By Theorem 2 each of them is small or large. If `x ≤ y` in every coordinate and `y` is small, then `x` is small; if `x` is large, then `y` is large.

Let `U` be the set of all `x` in the box with `x ≥ q` for some large `q` in `Q`, and `L` the set of all `x` with `x ≤ q` for some small `q` in `Q`. Every point of `U` is large, every point of `L` is small, and `U` and `L` are disjoint. Let `e = (1,...,1)`. Let `x` be a point of the box outside `L`, and `t > 0` with `x + te` in the box. Take a rational point `q` between `x` and `x + te` in every coordinate. It is not small, so it is large, and `x + te` is in `U`. In the same way `x - te` is in `L` if `x` is not in `U`.

So on each line parallel to `e` the box is split into a part in `L` and a part in `U`, with at most one point between them that belongs to one of them or to none. Let `S` be the set of these dividing points. For `p` orthogonal to `e` write the dividing point as `p + f(p) e`. If `|p - p'| ≤ r` in every coordinate, then `p' + (t+r) e ≥ p + te`. So `f(p') ≤ f(p) + r`, whenever both are defined, and `f` is Lipschitz. A Lipschitz graph has volume 0 and dimension at most `d - 1`. ∎

## 8. Where the assumptions are used

- *Monotone:* for the limits `T -> ∞` and `ε -> 0`, and to compare different `θ`.
- *Fresh noise:* in Lemma 1 and in (b').
- *(T):* only in (1). Without it a large share could consist of vertices that recover at once, and then "large" could end within a bounded time.
- *Symmetric weights, bounded degrees, local limits:* not used.
