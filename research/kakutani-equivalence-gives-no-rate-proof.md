---
rg: 2
id: kakutani-equivalence-gives-no-rate-proof
kind: route
title: "Nested loops whose lengths depend a little on every digit: a small loss for order preserving matchings, a large one for cheap rearrangements"
target: kakutani-equivalence-gives-no-rate
requires: [odometer-price-is-decided-by-names, prices-of-orbit-equivalence-with-odometers]
---

Theorem A, the class `Φ`, the facts (F1) to (F3), `d_φ` and φ-LK are those of `odometer-price-is-decided-by-names` and its proof. The proof in Section 3 follows the scheme of Proposition 2 in `prices-of-orbit-equivalence-with-odometers-proof`.

**Theorem.** *Let `φ` be concave, nondecreasing, unbounded, `φ(0) = 0`, `φ(t)/t -> 0`. There is an ergodic `T` of entropy 0 that is loosely Bernoulli, so evenly Kakutani equivalent to every odometer (Ornstein, Rudolph, Weiss), and that is not φ-integrably orbit equivalent to any odometer.*

With part 4 of `prices-of-orbit-equivalence-with-odometers`: for each unbounded sublinear `φ` neither of the relations "Kakutani equivalent" and "φ-integrably orbit equivalent" implies the other, not even against odometers.

**Idea.** An order preserving matching may leave letters unmatched, a few everywhere. A cheap bijection may not: every place must be used, and no letter may travel far. Let the new block run through nested loops, and let the time spent in a loop depend a little on each of the `K` digits that describe the loop: `1 + δ(±z_1 ± z_2 ± ... ± z_K)`. For two different sign patterns the two times differ by about `δ√K`: small, so the blocks are close for order preserving matchings. But a cheap bijection has to balance the time at every scale separately, and loses about `δ` at each of the `K` digits, so `δK` in total: large.

## 1. The transformation

For `i >= 1` let

    K = K_i = 2^(8i),    δ = 2^(-6i),    κ = 2^(-i),    q = q_i = 2^(K/8).        So  δ√K = 2^(-2i),  δK = 2^(2i).

*Code.* Choose vectors `C(y) ∈ {1,-1}^K`, `y ∈ F_q`, such that any two differ in at least `K/4` and at most `3K/4` places. This is possible by greedy choice: each vector excludes at most `2 · 2^(0.812 K)` others, and `2^(0.188K - 1) >= 2^(K/8)`.

*Stopped walks.* For `σ ∈ {1,-1}^K` and `z ∈ {1,-1}^K` let `M_(K+1) = 0` and, for `k = K, K-1, ..., 1`,

    M_k = M_(k+1) + σ_k z_k   if δ|M_(k+1)| < κ,        M_k = M_(k+1)   otherwise.

`M_k` depends on `z_k, ..., z_K` only. `δ|M_k| <= κ + δ < 5/8`. The mean of `M_k` over `z_k = 1, -1` is `M_(k+1)`. Under the uniform measure on `z` the mean of `M_1²` is at most `K`, and the walk is stopped (some `δ|M_k| >= κ`) with probability at most `P = 2 exp(-κ²/(2δ²K)) = 2 exp(-2^(2i)/2)` (Azuma).

*Types.* `T` is built by cutting and stacking without spacers. The types of stage `i` are the pairs `(p, z) ∈ F_q × {1,-1}^K`; there are `m_i = 2^(9K/8)`. All towers of a stage have the same height `H_i` and width; `H_1 = 1`. For the step from `i` to `j = i+1` note that `m_j = 2^(9·256 K/8) = q^2304`. So we can number the types of stage `j` by different polynomials `f` over `F_q` of degree less than `D = 2304`; two of them agree in fewer than `D` points.

*The new blocks.* Let `f` be a type of stage `j`, `v ∈ {1,-1}`, `p ∈ F_q`; let `M_k` be the walk for `σ = C(f(p))`. For integers `r` (a multiple of `2^(6i)`) and `N_1, ..., N_K` define words in the old types:

    Y_0(z_1, ..., z_K) = (p, z)^( r (1 + vδ M_1(z)) ),
    Y_k(z_(k+1), ..., z_K) = ( Y_(k-1)(1, z_(k+1), ..., z_K)  Y_(k-1)(-1, z_(k+1), ..., z_K) )^(N_k),    1 <= k <= K.

Let `R = rH_i` and `Λ_k = 2^k N_1 ... N_k R`, `Λ_0 = R`. By the mean value property of the walk the length of `Y_k`, in points, is

    |Y_k(z_(k+1), ..., z_K)| = Λ_k ( 1 + vδ M_(k+1) ).                                         (1)

So `Y_K` has the length `Λ_K` for all `f, v, p`. The new block is `B_f = product over v, then over p, of Y_K`, with the height `H_j = 2qΛ_K`. In it the type `(p,z)` occurs for the time `N_1...N_K R ((1 + δM_1) + (1 - δM_1))`: the same for all types. So the widths fit. As in `prices-of-orbit-equivalence-with-odometers-proof`, `T` is ergodic and has entropy 0.

*Size of the numbers.* Let `W = W_i = 2^i (K_i + 2)`. Choose one after the other, as large as needed (`φ` is unbounded):

    u_0  with  φ(u_0) >= W H_i,            then r with φ(R/W) >= W u_0  and  R >= 4^j W H_i;
    u_k  with  φ(u_k) >= 4W Λ_(k-1),       then N_k with φ(Λ_k/W) >= W u_k,        k = 1, ..., K.

## 2. `T` is loosely Bernoulli

Compare `B_f` and `B_g`. They consist of runs of the same old types in the same order; only the lengths of the runs differ, `r(1 + vδM_1)` against `r(1 + vδM'_1)`. Match each run with the corresponding run as far as possible. The share of unmatched letters is at most the mean of `δ|M_1| + δ|M'_1|`, so at most `2δ√K = 2 · 2^(-2i)`. So, up to this share, all blocks of level `j` have order preserving matchings with one of them, and names of a length `n` much larger than `H_j` are sequences of blocks of level `j`, up to the share `2H_j/n` at the two ends. Since `2^(-2i) -> 0`, for each finite partition the names of length `n` of most points are close to one word in the `f`-bar distance, for large `n`. For entropy 0 this is loosely Bernoulli. ∎

## 3. `T` is not φ-LK

Let `C_0 = max(1, φ(1))`, so `φ(u) <= C_0 u` for `u >= 1`. Let `ε = 1/16`, `i_0` large, `c = ℓ_(i_0)` the type of level `i_0`. If `T` were φ-LK, then by Lemma 1 of `odometer-price-is-decided-by-names-proof` there would be a centre for ALL large `n`. So it is enough to exclude the lengths `n = 2^J H_J` for large `J > i_0`. Suppose that a word `w` of length `n` is a centre: `d_φ(c_n(x), w) < ε` for all `x` outside a set of measure `ε`. Take `x, x'` independent. With positive probability both are not exceptional, `x, ..., T^(n-1) x` lies in one run of a type `a` of level `J` (a word `Y_0` of the step from `J` to `J+1`; its length is at least `4^J H_J`), the same for `x'` with a type `b`, and `a != b`. Fix such `x, x'` and the best bijections `θ, θ'` onto the places of `w`.

For a place `y ∈ [0,n)` let `ℓ_j(y)` be the type of level `j` of `x` at the time `θ^(-1)(y)`, and `ℓ'_j(y)` that of `x'` at `θ'^(-1)(y)`. Let `g_j` be the share of all `y` with `ℓ_j(y) = ℓ'_j(y)`. Then `g_J = 0` and `g_(i_0) >= 1 - 2ε`. We show for `i_0 <= i < J`, `j = i+1`, with a constant `C_1` that depends on `C_0` only,

    g_i  <=  g_j + exp(-2^(2i)/8) + 2P + D/q + C_1 2^(-i).                                      (2)

The sum over `i >= i_0` is less than `1/4` for large `i_0`: a contradiction.

**Windows.** Fix a step `i -> j` and `0 <= k <= K`. The *regions of rung `k`* are the pieces `Y_k` in the orbits. They have length at least `Λ_k/3`, and inside the region is periodic: for `k = 0` with the period `H_i`, for `k >= 1` with a period of at most `4Λ_(k-1)`, namely `Y_(k-1)(1,.) Y_(k-1)(-1,.)`. Cut `[0,n)` into intervals `U` of length `u_k`, with a random offset. As in `prices-of-orbit-equivalence-with-odometers-proof`, Proposition 2:

(A) The `U` for which `θ^(-1)(U)` has a diameter larger than `Λ_k/W` cover at most the share `2C_0/W`, since `φ(Λ_k/W) >= W u_k`, and the steps without a break contribute at most `C_0 u_k` to the sum of the `φ(jumps)` along `U`. So the breaks in `U` pay at least `(W - C_0) u_k`.
(B) The other `U` for which `θ^(-1)(U)` is not contained in one region consist of points at distance at most `Λ_k/W` from an end of a region: at most the share `20/W`.
(C) Call a point *leaky* if within one period (at most `H_i`, or `4Λ_(k-1)`) after it `θ` leaves the interval `U` or the time leaves `[0,n)`. The mean share of leaky points is at most `3C_0/W`, since `φ(u_k)` is at least `W` times the period.
(D) If `θ^(-1)(U)` lies in one region, the share of the time that the periodic word spends in a given part of its period is, among the points of `U`, right up to the share of the leaky points in `U`. For cut `θ^(-1)(U)` into maximal runs of consecutive times. In a run of length `L` the rest after the full periods has at most `min(L, period)` points, and at least that many points at the end of the run are leaky.

The same holds for `θ'`. We choose for each step and rung one offset for which the leaky share of `x` and of `x'` together is at most `6C_0/W`. Call `U` *good* if it is in none of the exceptional sets of (A), (B) for `x` and `x'`. So for each step and rung all errors together are at most `C_2/W_i`; there are `K_i + 1` rungs in a step.

**Bad points of the step.** Let `y` be with `a = ℓ_j(y) != ℓ'_j(y) = b`. For `j < J` use the windows of rung 0 of the next step `j -> j+1`; for `j = J` use the whole of `[0,n)`, which contains at least `2^J - 2` full periods. In a good window `x` runs periodically through `B_a` and `x'` through `B_b`. In `B_a` all old types have equal shares. So, up to an error `C_2 2^(-i)`, the share of all `y` with `ℓ_j(y) != ℓ'_j(y)` for which

- the type `(p,z) = ℓ_i(y)` has `f_a(p) = f_b(p)`, is at most `D/q`;
- the walk of `x` for the type `ℓ_i(y)` in `B_a`, or that of `x'` for `ℓ'_i(y)` in `B_b`, is stopped, is at most `2P`.

**Digit by digit.** Let `G_k`, `0 <= k <= K`, be the set of all `y` such that `ℓ_j(y) = a != b = ℓ'_j(y)`; the types `ℓ_i(y) = (p,z)`, `ℓ'_i(y) = (p',z')` satisfy `p = p'`, `f_a(p) != f_b(p)`, and `z_l = z'_l` for all `l > k`; and both walks are not stopped above `k`, that is `δ|M_l| < κ`, `δ|M'_l| < κ` for all `l > k`. If `ℓ_i(y) = ℓ'_i(y)` and `ℓ_j(y) != ℓ'_j(y)`, then `y` is in `G_0` or is a bad point. So we have to estimate `G_0`.

Let `v, v'` be the signs of the parts of `B_a`, `B_b` in which `y` sits, `σ = C(f_a(p))`, `σ' = C(f_b(p))`, and let `𝒟(y)` be the set of all `k` with `vσ_k != v'σ'_k`. By the choice of the code `|𝒟(y)| >= K/4` on `G_K`. Give `y ∈ G_k` the weight `(1 - δ/2)^(#{l ∈ 𝒟(y) : l <= k})`, and let `S_k` be the total weight of `G_k` divided by `n`. Then `S_K <= (1 - δ/2)^(K/4) <= exp(-δK/8) = exp(-2^(2i)/8)`, and `S_0 = |G_0|/n`. We show `S_(k-1) <= S_k + C_3/W`.

Take a good window `U` of rung `k`. For `x` it lies in one region `Y_k(z_(k+1), ..., z_K)` with fixed `a, v, p`, and for `x'` in one region with fixed `b, v', p'` and `z'_(k+1), ..., z'_K`. So `U` is contained in `G_k` or disjoint from it, and `𝒟` is constant on `U`. Let `U ⊂ G_k`. By (1) the share of the time that `x` spends in the half `z_k = 1` of its period is

    π  =  (1 + vδ(M_(k+1) + σ_k)) / (2(1 + vδM_(k+1)))  =  1/2 + vσ_k δ / (2(1 + vδM_(k+1))),

and `π' = 1/2 + v'σ'_k δ/(2(1 + v'δM'_(k+1)))` for `x'`. By (D) the share of `y ∈ U` with `z_k = z'_k` is at most `min(π,π') + min(1-π, 1-π') = 1 - |π - π'|`, plus twice the leaky share. If `k ∈ 𝒟`, the two deviations from `1/2` have opposite signs, and `|π - π'| >= δ/(1 + κ) >= δ/2`. So the part of `G_(k-1)` in `U` has at most the weight of `U` in `S_k`, up to the leaky points. Sum over all `U`. ∎

Altogether `|G_0|/n <= exp(-2^(2i)/8) + K C_3/W`, and this gives (2). So `T` is not φ-LK. By Theorem A it is not φ-integrably orbit equivalent to any odometer. ∎

## 4. Which transformations are φ-LK for all `φ ∈ Φ`?

Rank one is (`odometer-price-is-decided-by-names-proof`, Section 3). By the theorem not all loosely Bernoulli transformations of entropy 0 are. More precisely, for each single unbounded `φ` some of them fail.

For a finite partition `c` and `η > 0` let `A_c(η) ∈ [0,∞]` be the infimum of all `A` such that for infinitely many `n` there is ONE word `w` of length `n` with the following property. For all `x` outside a set of measure `η` there is a bijection from `c_n(x)` to `w` for which the breaks (of `θ` and `θ^(-1)`) and the wrong letters are together at most `ηn`, and the sum of the jumps of all breaks is at most `An`. `A_c(η)` does not decrease when `η` decreases.

**Proposition.**
(S) *If for each `c` the numbers `A_c(η)` stay bounded as `η -> 0`, then `T` is φ-LK for every `φ ∈ Φ`.*
(N) *If `T` is φ-LK for every `φ ∈ Φ`, then `A_c(η) < ∞` for all `c` and all `η > 0`.*

*Proof of (S).* Let `A` be larger than all `A_c(η)`. By (F3), with at most `ηn` breaks and jumps of total length at most `An`, the cost is at most `η + ηφ(A/η)`. This tends to 0 with `η`, since `φ(t)/t -> 0`. ∎

*Proof of (N).* Let `A_c(η) = ∞`. So for each `A = 1, 2, ...` there is an `n_A` such that for `n >= n_A` there is no such word. We may take `n_A` increasing, as fast as we like. Then there is a `φ ∈ Φ` with `φ(t) >= t/A` for `0 <= t <= n_(A+1)`, for every `A`. (Take the slope 1 on `[0, n_1]` and the slope `1/A` on `[n_A, n_(A+1)]`.) Let `n_A <= n < n_(A+1)`, and suppose that `w` is a centre with `d_φ(c_n(x), w) < min(η, 1)` outside measure `η`. All jumps are at most `n`, so their sum is at most `A` times the sum of their prices, so at most `An`. The breaks and wrong letters are at most `ηn`. This contradicts the choice of `n_A`. So there is no centre for any `n >= n_1`, and `T` is not φ-LK. ∎

*Open.* What happens if `A_c(η)` is finite for each `η` and tends to infinity. An attempt to prove that (N) is also sufficient broke here: from `A_c(η) < ∞` one gets only the cost `η + ηφ(A_c(η)/η)`, and this need not become small.

*Open.* Whether (S) implies loosely Bernoulli. Part 4 of `prices-of-orbit-equivalence-with-odometers` gives for each `φ` a `T` that is not loosely Bernoulli, but not one `T` for all `φ`.

## 5. A positive result: matchings with a rate

Two words `w, w'` of length `n` are *e-matched* if there is an order preserving partial matching of equal letters that leaves at most `en` letters unmatched on each side (so `f`-bar at most `e`). The obvious way to complete such a matching to a bijection moves about `en` single letters over distances up to `n`. This costs `eφ(n)`, far too much. With a ladder of scales it costs `e` times the number of rungs.

**Lemma.** *Let `φ ∈ Φ`, and let `ℓ_0 < ℓ_1 < ... < ℓ_K`, `n <= ℓ_K`, be integers with `ℓ_(k+1) >= 2ℓ_k`. If `w` and `w'` are e-matched, then*

    d_φ(w, w')  <=  C ( e (K + 1 + φ(ℓ_0))  +  (1 + φ(ℓ_0))/ℓ_0  +  sum over 0 <= k < K of (1 + φ(ℓ_(k+1)))/ℓ_k  +  (1+φ(n))/n )

*with an absolute constant `C`.*

*Proof.* If the place 0 of `w` is matched to a place `i' > 0`, leave out this pair. Then `en >= 1`, since the place 0 of `w'` was unmatched, so `e` grows at most by the factor 2, and we may choose `λ(0) = 0` below. Let `λ: [0,n] -> [0,n]` be a nondecreasing integer function with `λ(i) = i'` and `λ(i+1) >= i'+1` for matched pairs `(i,i')`. For an interval `I = [a,b)` let `v(I)` be the number of unmatched places of `w` in `I` plus the number of those of `w'` in `[λ(a), λ(b))`. Then `|(λ(b) - λ(a)) - (b - a)| <= v(I)`, and `v` is additive, with total at most `2en`.

*Claim.* Let `I = [a, a+m)` with `m <= ℓ_k` and `I' = [λ(a), λ(a)+m)`, contained in `[0,n)`. Then there is a bijection `I -> I'` for which the number of wrong letters is at most `(4k + 4) v(I)`, and the breaks can be listed as follows: for each rung `k' < k` some breaks with jumps at most `ℓ_(k'+1)`, and some breaks with jumps at most `ℓ_0`. The numbers are counted below.

*Rung 0.* If `m <= ℓ_0`, send each matched `i ∈ I` with partner in `I'` to its partner, and the other places of `I` in order to the other places of `I'`. There are at most `2v(I)` such others (the partner of a matched `i` can be outside `I'` only if it is beyond the end, for at most `v(I)` places). So there are at most `C(v(I) + 1)` breaks on each side, with jumps at most `ℓ_0`.

*From `k` to `k+1`.* Let `ℓ_k < m <= ℓ_(k+1)`. If `v(I) >= m`, take any shift: all letters may be wrong, `m <= v(I)`, no break. Otherwise leave out the last `v(I)` places of `I`. The rest `[a, a+m-v(I))` has a `λ`-image inside `[λ(a), λ(a)+m)`. Cut it into intervals `I_b = [a_b, a_(b+1))` of length `ℓ_k` (the last one may be shorter). If `v(I_b) < |I_b|`, let `A_b` be `I_b` without its last `v(I_b)` places, and `A'_b = [λ(a_b), λ(a_b) + |A_b|)`. Since `λ(a_(b+1)) - λ(a_b) >= |I_b| - v(I_b)`, the `A'_b` are disjoint, and they lie in `I'`. Apply the claim for `k` to each `A_b, A'_b`. What is left of `I` consists of at most one interval at the end of each `I_b` and one at the end of `I`; what is left of `I'` consists of at most one gap after each `A'_b` and one at the beginning. Send the first, in order, to the second. This gives at most `v(I) + sum of v(I_b) <= 2v(I)` more letters that may be wrong, and at most `C(m/ℓ_k + 1)` breaks on each side with jumps at most `ℓ_(k+1)`.

*Sum.* The number of intervals treated at rung `k` is at most `2n/ℓ_k + K` or, more simply, at most `C(n/ℓ_k + 1)`: each interval of length `m` at rung `k+1` has at most `m/ℓ_k + 1` parts, it is longer than `ℓ_k` (otherwise it is passed on without a cut), and `ℓ_(k+1) >= 2ℓ_k`. So the wrong letters are at most `C(K+1) en`. The breaks with jumps at most `ℓ_(k+1)` number at most `C(n/ℓ_k + 1)`, those of rung 0 at most `C(en + n/ℓ_0 + 1)`. ∎

**Corollary 1 (powers).** *Let `0 < s < 1`, `φ(t) = t^s`. Then*

    d_φ(w, w')  <=  C_s ( e log log n  +  e ℓ^s  +  ℓ^(-(1-s)/2) )      for every 2 <= ℓ <= n^(1/2), ℓ large depending on s.

*Proof.* Take `ℓ_0 = ℓ`, `ℓ_(k+1) = ⌈ℓ_k^σ⌉` with `σ = (1+s)/(2s) > 1`. Then `φ(ℓ_(k+1))/ℓ_k` is about `ℓ_k^(σs - 1) = ℓ_k^(-(1-s)/2)`, and the sum is at most a constant times its first term. The number of rungs is `O(log log n)`. ∎

**Corollary 2.** *Suppose that for every finite partition `c` there are `n -> ∞` such that all names `c_n(x)`, for `x` outside a set of measure `e(n)`, are `e(n)`-matched to one word, with `e(n) log log n -> 0`. Then `T` is `t^s`-LK for every `s < 1`, so `p*(T) = 1`.* (Take `ℓ -> ∞` so slowly that `e(n) ℓ^s -> 0`.)

By the theorem some condition of this kind is needed. With `φ(t) = log(1+t)` it gives a loosely Bernoulli `T` of entropy 0 that is not `t^s`-integrably orbit equivalent to an odometer for any `s > 0`, so `p*(T) = 0`.
