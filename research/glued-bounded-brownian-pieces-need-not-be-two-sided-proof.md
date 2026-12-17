---
rg: 2
id: glued-bounded-brownian-pieces-need-not-be-two-sided-proof
kind: route
title: "Proof by counting the mass of coalescing walkers"
target: glued-bounded-brownian-pieces-need-not-be-two-sided
requires: []
---

Steps 2 and 3 use two ideas of the [linked draft](glued-bounded-brownian-pieces-via-linked-draft.md): the martingale, and plain pieces that separate the windows. Step 1 replaces its Proposition 4.

## Notation

`w` is a continuous path on the line, `W` the law of two-sided Brownian motion, and `(θ_s w)(t) = w(s+t) - w(s)`. Under `W` the law of `w` does not change under `θ_s`. Put

`f_w(x) = min( first t >= x+1 with w(t) = w(t-1),  x+2 )`.

An active piece that starts at `x` in the path `w` ends at `f_w(x)`. A plain piece ends at `x+1`. We use:

- `x+1 <= f_w(x) <= x+2`, and `f_w` is non-decreasing, since both terms of the minimum are.
- `f_(θ_s w)(x) = f_w(x+s) - s`. So under `W` the law of `(f_w(x+s) - s)_x` does not depend on `s`.
- Whether `f_w(x) = z` depends only on `w` on `[x,z]`. (The active rule is a stopping time.)

Fix an order. For `n > m >= 0` let `Φ = Φ_(n,m)` be the map that applies the rules of the pieces `-n, -n+1, ..., -m-1`, in this order. Let `S_k` be the start of piece `k` in `X`, so `S_0 = 0`. The path `θ_(S_(-n)) X` is on `[0,∞)` a Brownian motion, by the strong Markov property, and `Φ_(n,m)`, read in the path `X`, sends `S_(-n)` to `S_(-m)`.

## Step 1. Gathered mass excludes a Brownian past

**Lemma 1.** Suppose that for every `m` and `H`

`sup_n W( Leb{ y >= 0 : Φ_(n,m)(y) = Φ_(n,m)(0) } >= H ) = 1`.

Then there is no random time `S` for which `(X_(S-t) - X_S), t >= 0`, is a Brownian motion.

*Proof.* Suppose there is one. As `S_(-m) -> -∞`, some `m` has `P(S_(-m) <= S) > 0`. Fix it. For `j = 1, 2, ...` choose `n_j` such that the probability in the lemma, with `H = 4^j`, is at least `1 - 2^(-j)`. Write `Φ_j` for `Φ_(n_j,m)` and put

`Z_j(w) = { z : Leb{ y : Φ_j(y) = z } >= 4^j }`.

*(a) A Brownian path.* For `M > 0`, Fubini and the invariance of `W` give

`E_W Leb{ y : Φ_j(y) in [-M,M] } = ∫ W( y + Φ_j(0) in [-M,M] ) dy = 2M`.

Each point of `Z_j` in `[-M,M]` uses up `4^j` of this mass. With `M = 2^j`: `W( Z_j meets [-2^j, 2^j] ) <= 2·2^j / 4^j = 2^(1-j)`. By Borel-Cantelli, for `W`-almost every `w` the set `Z_j(w)` misses `[-2^j, 2^j]` for all large `j`.

*(b) The path X.* From `S_(-n_j)` on, `X` is a Brownian motion, and the walker that starts there ends at `S_(-m)`. Starts before `S_(-n_j)` can only add mass. So `P( S_(-m) in Z_j(X) ) >= 1 - 2^(-j)`, and almost surely `S_(-m)` is in `Z_j(X)` for all large `j`.

*(c) Together.* Let `w` be equal to `θ_S X` on `(-∞,0]` and continue it by an independent Brownian motion on `[0,∞)`. Then `w` has law `W`. Whether `Φ_j(y) = z` depends only on the path on `[y,z]`. So on the event `S_(-m) <= S` the point `S_(-m) - S <= 0` lies in `Z_j(w)` for all large `j`. It lies in `[-2^j, 2^j]` for all large `j` too. This event has positive probability, against (a). ∎

## Step 2. Independent copies of the map make any two walkers meet

**Lemma 2.** Let `f_1, f_2, ...` be the maps `f_w` of independent two-sided Brownian motions. For `x > 0` the walkers `U_n = f_n(...f_1(0))` and `V_n = f_n(...f_1(x))` agree for all large `n`, almost surely.

*Proof.* `D_n = V_n - U_n >= 0`, since the maps are non-decreasing. As `f_(n+1)` is independent of the past, given the past with `D_n = d` the next increment of `D` has the law of

`Δ_d = f(d) - d - f(0)`.

Here `f(d) - d` and `f(0)` have the same law, so `Δ_d` has mean 0. So `D_n` is a non-negative martingale and converges almost surely.

*The limit is 0.* Let `0 < α <= 1/2` and `α < β`. Let `φ` rise linearly from 0 to 2 on `[0, α/2]` and then fall with slope -1. Then `φ(1) - φ(0) = 1 + α/2`, and `φ(t) - φ(t-1) = -1` for `t >= 1 + α/2`. With positive probability a Brownian path that starts at 0 stays within 1/4 of `φ` on `[0, β+2]`. On this event `w(t) - w(t-1)` differs from `φ(t) - φ(t-1)` by less than 1/2. So its first zero after 1 lies in `(1, 1+α)`, and it has none in `[1+α, β+2]`. Hence `f(0) < 1+α`, and `f(d) = d+2` for all `d` in `[α,β]` at once, which gives `Δ_d = 2 - f(0) > 1 - α >= 1/2`. If `D_n` stayed in `[α,β]` for all large `n`, it would therefore jump by more than 1/2 infinitely often, by the conditional Borel-Cantelli lemma. This contradicts convergence.

*The value 0 is reached.* Take the path with slope 1 on `[0, 3/2]` and slope -8 on `[3/2, 2]`. It has `w(t) - w(t-1) = 1` on `[1, 3/2]` and `w(2) - w(1) = -7/2`. With probability at least some `p > 0` a Brownian path stays within 1/4 of it on `[0,2]`. Then the first zero `z` of `w(t) - w(t-1)` after 1 lies in `(3/2, 2)`, and `f(d) = z` for all `d` in `[0, 1/2]`. So whenever `D_n <= 1/2`, the walkers meet in the next step with probability at least `p`. As `D_n -> 0`, they meet almost surely, and then they stay together. ∎

## Step 3. A loose order gathers mass

Let the order be loose. Fix `m`, an integer `H >= 1` and `η > 0`. By Lemma 2 and bounded convergence there is a `J` such that the walkers from 0 and `x` have met after `J` steps with probability at least `1 - η`, on average over `x` in `[0, 2H]`.

Choose `J` successive active pieces with numbers below `-m` and at least `J + 2H + 2` plain pieces between neighbours. They exist: take a stretch as in the definition of "loose" for `J + 2H + 2 + m`, and leave out its last `m` active pieces. Let `-n` be the number of the first of the `J` pieces, and apply `Φ_(n,m)` to `x` in `[0, 2H]`.

Let `g_i >= J + 2H + 2` be the number of plain pieces between the active pieces number `i` and `i+1` of the stretch (`i = 0, 1, ...`), and `G_i = g_0 + ... + g_(i-1)`. When a walker is about to do active step `i`, it stands at `G_i + u_i` with `u_i` in `[i, 2i + 2H]`, and

`u_(i+1) = f_w(G_i + u_i) - G_i = f_(θ_(G_i) w)(u_i)`.

This step reads `w` only on the window `L_i = G_i + [i, 2i + 2H + 2]`. For `i <= J - 2` the next window starts at `G_i + g_i + i + 1`, which is larger than `G_i + 2i + 2H + 2`. So the windows are disjoint, and the `J` steps have the same joint law as with independent copies of the map. After them the walkers from 0 and `x` agree with probability at least `1 - η`, on average over `x`. Walkers that agree stay together under the remaining rules of `Φ_(n,m)`. Hence the expected length of `{ x in [0,2H] : Φ(x) ≠ Φ(0) }` is at most `2Hη`, and

`W( Leb{ x in [0,2H] : Φ(x) = Φ(0) } < H ) <= 2η`.

This is the hypothesis of Lemma 1, and the theorem follows. ∎

## The remarks in the claim

- *Orders from a coin, then kept fixed.* An infinite sequence of independent fair coins contains every finite word almost surely, so it is loose. The same holds for any coin that shows both sides.
- *Gaps that tend to infinity.* Such an order is loose by definition.
- *Orders that are periodic towards the past.* From some piece `-n` backwards, one period is one piece of a sequence of i.i.d. pieces with bounded length. Continue it periodically to all numbers: by Theorem 5.1 of Burdzy and Scheutzow the glued path is a two-sided Brownian motion from some random time. Its past and future at `S_(-n)` are independent, and the future is a Brownian motion. The same is true for `X`, with the same past. So both paths, seen from `S_(-n)`, have the same law.
- *Problem 7.7 of Burdzy and Scheutzow.* `X` is a backward Brownian motion if there are random times `R_1, R_2, ...` tending to `+∞` such that the past from each `R_i` is a Brownian motion. The theorem excludes even one such time. By Theorem 1.1 of Shmalo (5 December 2026, named on the page of the claim) this also follows once `X` is known not to be a two-sided Brownian motion.

## Origin

An AI agent (Claude) found a first version before it opened the draft. That version had the same Step 1, a more complicated rule, and coins read off from the path at very small scales in place of Step 3. After reading the draft it took over the martingale and the separating plain pieces. A second AI agent, who did not write it, has read this proof step by step and found no gap.
