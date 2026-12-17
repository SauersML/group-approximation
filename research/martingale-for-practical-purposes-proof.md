---
rg: 2
id: martingale-for-practical-purposes-proof
kind: route
title: "Convexity gives few paths, entropy counts the coin flips, and yesterday's gain times today's gain has mean equal to the squared edge"
target: martingale-for-practical-purposes
requires: []
---

Notation and definitions are those of the claim. `B` is Brownian motion on `[0,1]`.

## Theorem 1

**Step 1, few samples suffice.** Let `Φ` be an integrable random vector in `R^r` with mean `a`, and `Φ_1, Φ_2, ...` independent copies. We show: almost surely, `a` is in the convex hull of `Φ_1, ..., Φ_K` for some finite `K`.

Let `S` be the support of `Φ` and `L` its affine hull. The point `a` is in the interior of `conv S` relative to `L`. If not, there is an affine function `ℓ`, not constant on `S`, with `ℓ ≥ ℓ(a)` on `S`. Since `E ℓ(Φ) = ℓ(a)`, we get `ℓ(Φ) = ℓ(a)` almost surely, so `ℓ` is constant on `S`, a contradiction. So there are finitely many points of `S` whose hull contains `a` in its interior relative to `L`. This stays true when these points are moved a little inside `L`. Almost surely all samples lie in `L`, and each small neighbourhood of a point of `S` is visited. This proves the step.

**Step 2, the paths.** Take `r = m + 1` and `Φ = (B_(T_1), ..., B_(T_m), max B)`. It is integrable, because every entry is bounded by `max |B|`. Its mean is `(0, ..., 0, √(2/π))`, by optional stopping and the reflection principle. Draw independent Brownian paths. Almost surely all of them are in `A`. Two of them, `B` and `B'`, differ at arbitrarily small times, because `(B - B')/√2` is a Brownian motion. By Step 1 the mean is a convex combination of the values of `Φ` on finitely many of these paths. By Carathéodory's theorem in `R^(m+1)`, at most `m + 2` of them are enough. Let `Y` be the random path with these weights.

**Step 3.** Then `E Y_(T_i) = 0` and `E max Y = √(2/π)`. The paths of `Y` are finitely many and any two differ at arbitrarily small times, so the path is known in the right-continuous filtration at time 0. Hence the first time at which `Y` takes its maximum is a stopping time `T`, and `E Y_T = E max Y`. (Without right-continuity: use `max(T, ε)`, which is a stopping time for small `ε` up to an error that tends to 0 with `ε`, by continuity of the finitely many paths.)

**Countable lists.** For rational `s < t` let `𝒜_s` be a countable family of events, closed under intersection and containing the whole space, that generates the σ-field of the path up to `s`. Take all constant times `s`, and all times "`t` on `A`, `s` off `A`" with `A` in `𝒜_s`. If all of them are fair, then `E[(X_t - X_s) 1_A] = 0` for `A` in `𝒜_s`. By the monotone class theorem this holds for every event known at `s`. So `X` is a martingale at rational times, and by continuity and the integrable maximum at all times.

## Theorem 2

A `±1` walk is a probability vector on the `2^n` sign sequences. The uniform one is fair, so the vector `(X_(T_1), ..., X_(T_m))` has mean 0 under it. By Carathéodory's theorem in `R^m` some law on at most `m + 1` sequences also gives mean 0. Its entropy `H` is at most `log_2(m+1)`.

Let `p_t` be the conditional probability of an up-step at time `t`, given the past, and `h(p)` the entropy of a coin with bias `p`, in bits. The chain rule says `H = E Σ_t h(p_t)`. For all `p`

`2 min(p, 1-p) ≤ 4p(1-p) ≤ h(p)`.

* The martingale part has variance `E Σ 4 p_t (1 - p_t) ≤ H`.
* Betting one unit on the likelier side wins `|2p_t - 1| = 1 - 2 min(p_t, 1-p_t)` on average in step `t`. The total is at least `n - H`.

**Sharpness.** Let `m = 2^k - 1`. For each sign sequence `v` of length `j < k` let `T_v` be the first time at which the walk has left the path `v`, or `j + 1` if it follows `v` for all `j` steps. This is a stopping time, and `X_(T_v) = Σ_u ξ_(|u|+1) 1{the walk starts with u}`, where `u` runs over the initial parts of `v`, from the empty one to `v` itself, and `ξ` are the steps. If all `E X_(T_v) = 0`, then by induction on `j` every single term has mean 0. So the first `k` steps are fair coin flips. Then the entropy is at least `k`, the martingale part has variance at least `k`, and no strategy wins anything on average in the first `k` steps.

**Theorem 2'** (found by the reader). For each of the `2^k` sign sequences `u` of length `k` draw a sequence `g(u)` of `n - k` signs, all independent and uniform. Let `X` be the walk whose first `k` steps `u` are fair coin flips and whose other steps are `g(u)`. For a fixed stopping time `T_i` let `Z_i(u)` be the value of `X_(T_i)` on the path `(u, g(u))`. Over the choice of `g`, the numbers `Z_i(u)` are independent for different `u` and lie in `[-n, n]`. Their expectations have average 0 over `u`, because this average is `E X_(T_i)` for the fair walk. By Hoeffding's inequality the average of `Z_i(u)` over `u` is larger than `ε` in absolute value with probability at most `2 exp(-2^k ε^2 / (2n^2))`. The same bound holds for the distance between the average of the maximum over the times `k, ..., n` and its mean. For the fair walk this mean is `E max_(j ≤ n-k) S_j`, because `S_k` has mean 0. By the condition on `k` the `m + 1` bad events together have probability below 1. So some `g` is good for all of them. For this `g` the path is known at time `k`. Let `T` be the first time from `k` on at which the maximum over `k, ..., n` is reached.

**The example.** Let `T` be the first visit to `a`, or `n`. Then `0 = E X_T = a P(max X ≥ a) + E[X_n; max X < a]`, which gives the bound in the claim.

## Theorem 3

Fix `s < t` and an event `A` known at `s`. Put `D(ω) = (X_t - X_s) 1_A` and `d(μ) = ∫ D dμ`. For real `u` let `T_u` be this rule with one day of data: if `D(ω_1) > u`, then stop tomorrow at `t` on `A` and at `s` off `A`; otherwise stop at `s`. The difference between the values of `T_u` and of the constant time `s` is

`G(u) = E[ 1{D(ω_1) > u} d(μ) ]`,

because the two days are independent given `μ`.

If `v_1 = 0`, then `G(u) = 0` for all `u`, and also `E d(μ) = 0` (always stop at `t` on `A`). For every real `x` we have `x = ∫_0^∞ 1{x > u} du - ∫_(-∞)^0 (1 - 1{x > u}) du`. Put `x = D(ω_1)`, multiply by `d(μ)` and take the mean. Fubini's theorem applies, since `E[|D(ω_1)| |d(μ)|] ≤ E D^2 < ∞`. The result is

`E[d(μ)^2] = E[D(ω_1) d(μ)] = 0`.

So `d(μ) = 0` for almost every `μ`. Do this for the countably many triples `(s, t, A)` used under "Countable lists". Almost every `μ` is then a martingale law at rational times. By right-continuity it is one at all times: `X_1` is integrable, so the values at rational times are uniformly integrable, and limits from the right may be taken.

**The bound.** If prices are in `[0,1]`, then `-1 ≤ D ≤ 1` and `x = ∫_(-1)^1 1{x > u} du - 1` for `x` in `[-1,1]`. So `E[d(μ)^2] = ∫_(-1)^1 G(u) du - E d(μ)`. Each `|G(u)|` and `|E d(μ)|` is a difference of two values of rules, so it is at most `2 v_1`. Hence `E[d(μ)^2] ≤ 4 v_1 + 2 v_1 = 6 v_1`.

## Theorem 4

Almost surely the `M` paths differ from each other at arbitrarily small times. If `μ` is known, the path of the day is known at time `0+`, so the best rule stops at its maximum. This gives `v_∞ = E max B = √(2/π)`. The minimum gives the same by symmetry.

Now let `N` days be given. Let `J` be the number of tomorrow's path and `S` the set of numbers seen so far. The numbers are independent of the paths, and `P(J ∈ S) = 1 - (1 - 1/M)^N`.

* **Upper bound.** Tell the trader also whether `J ∈ S`. Given `J ∉ S` and the past days, tomorrow's path is a Brownian motion independent of all the data, so every rule has mean 0 there. On `J ∈ S` a rule gets at most `max W_J`. Its mean on this event is `P(J ∈ S) E max B`, since the numbers are independent of the paths. The lower side is the same with the minimum.
* **The rule.** At time `0+` compare the path with the days seen. If it is one of them, stop at its maximum; if not, stop at once. This reaches the bound.

**The other side.** Let `g_i(μ)` be the mean gain of `T_i` under `μ`, and let `N` days be given. By Hoeffding's inequality the average gain of `T_i` over these days differs from `g_i(μ)` by more than `δ/8` with probability at most `2 exp(-N δ^2 / 32)`. For `N ≥ (32/δ^2) log(8m/δ)` the probability that this happens for some `i` is at most `δ/4`. Otherwise the rule with the best average so far has `g_i(μ) ≥ δ - δ/4`. In the bad case the loss is at most 1. So the value is at least `(3δ/4)(1 - δ/4) - δ/4 ≥ δ/4`, because `δ ≤ 1`.
