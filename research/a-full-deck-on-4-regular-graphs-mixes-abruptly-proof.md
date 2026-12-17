---
rg: 2
id: a-full-deck-on-4-regular-graphs-mixes-abruptly-proof
kind: route
title: "Two copies of a card with the same surroundings separate fast enough, and stars around a random independent set pay for the last cards"
target: a-full-deck-on-4-regular-graphs-mixes-abruptly
requires: [a-full-deck-on-cubic-graphs-mixes-abruptly, a-deck-with-a-fixed-share-of-blanks-has-cutoff, a-deck-with-blanks-on-random-regular-graphs-has-cutoff, k-cards-cost-a-twentieth-of-k-free-cards-on-every-network, a-random-greedy-set-bounds-the-energy-of-a-full-deck]
---

**Setting.** `P = 1/4` on the links of a connected 4-regular graph with `N` places, `N -> infinity`. All eigenvalues of `P` except one eigenvalue 1 are at most `sqrt(3)/2 + o(1)`. Nothing is asked of the smallest eigenvalue. `λ_2 = 1 - sqrt(3)/2 = 0.13397` is the gap of one card up to `o(1)`, and `V = 2λ_2 = 2 - sqrt(3)`. All but `o(N)` places of such a graph have a tree around them, up to any fixed distance (as in [C]). Layer `k` consists of the shapes with `k` boxes below the first row; `y = k/N` and `v = 1-y`.

**[C]** is the proof for cubic graphs, `a-full-deck-on-cubic-graphs-mixes-abruptly-proof`. Its sections 2 and 5 hold here with one change, named below. New are the two numbers that are compared: what the last cards lack, and what the energy pays. **[D]** is `a-deck-with-a-fixed-share-of-blanks-cutoff-proof`, and **[T]** is `k-cards-cost-a-twentieth-of-k-free-cards-on-every-network`, both as in [C].

## 1. Two copies of a card

As in [C], section 1, on the 4-regular tree. A pair of neighbouring copies comes closer with probability 1/4 and moves apart with probability 3/4, so `R = E e^{rτ}` solves `(2-r)R = 2(1/4 + 3R²/4)`. For `0 <= r <= V` let `R(r)` be the smaller root of

    3R² - 4(1 - r/2)R + 1 = 0.

It grows from `1/3` to `1/sqrt(3)`. Let `a(r) = 2(1-R)`. The network bound of [D], section 5, reads for `d = 4`

    G + aφ  >=  2ua/(2+a)      for every a > 0.

It is at least `r` as soon as `u >= u(r) := r/2 + r/a(r)`. Here `r/a = (3R-1)/(4R)` grows with `r`. So `u(r)` grows from 0 to

    u_c  =  u(V)  =  (2 - sqrt(3))/2 + (3 - sqrt(3))/4  =  (7 - 3 sqrt(3))/4  =  0.45096.

Let `ρ(u)` be the inverse function for `u <= u_c`, and `ρ(u) = V` above. The proof of Lemma 1 in [C] now gives `V_u(t) <= C e^{-(ρ(u)-ε)t}` for all `u` and `t`, with one `C` for each `ε > 0`.

**The first half of the time** is [C], section 2. (The condition on the density of the earlier cards, which stands at the start of [D], is used in section 5 of [D] only, and that section is replaced here.) One change: `u'(r) >= 1/2`, so `ρ` has slope at most 2, and with `m` classes the error is `2N/m` in place of `N/m`. So (1) of [C] holds with `θ(y)` = integral over `[1-y,1]` of `(1 - ρ(u)/V) du`.

**The value of θ.** We have `r = (4 - 3R - 1/R)/2`, so `dr = (1/2)(1/R² - 3) dR`, and

    θ(1)  =  (1/V) integral over [0,V] of u(r) dr
          =  V/4 + (1/(8V)) integral from 1/3 to 1/sqrt(3) of (3 - 1/R)(1/R² - 3) dR
          =  V/4 + (1/(8V)) [ -3/R - 9R + 1/(2R²) + 3 log R ]
          =  V/4 + (9 - 6 sqrt(3) + (3/2) log 3)/(8V)  =  0.06699 + 0.11925  =  0.18623.

## 2. What the energy pays

`a-random-greedy-set-bounds-the-energy-of-a-full-deck` gives this. Every place gets a random time in `[0,1]`, and it enters the set `𝓡` at its time if no neighbour is in `𝓡` yet. A coin puts each place of `𝓡` on side A or B. For a place outside `𝓡` let `n` be the number of its neighbours in `𝓡`, and `K` the number of places of `𝓡` at distance 2. Let `m_1` and `m_2` be the numbers of those on side A, and `m = m_1+m_2`. Let `P(n,K)` be the share of such places. On the tree the share of `𝓡` is `(1 - 3^{-1})/2 = 1/3`. For numbers `0 <= t <= 1`, `κ_0 = t²/V < 1` and `b(m_1,m_2) >= 0` put

    w = 1 + n/4 - κ_0,     Π = 1 - 2κ_0/3,     Λ = (2 + λ_2 - 2t)/V + 2/3,
    M = (1/Π) sum P w (1+b)/(1+b(m+1)),      Γ = (1/Π) sum P w b (m_1 + 8m_2/3),

the sums including the mean over the coins. Then on layer `k`, up to `o(N)`,

    L  >=  C(v) λ_2 N,        C(v)  =  Π(1-M)(1-v) / ( V (Λ + Π Γ (M + v(1-M))) ).

**The choice.** `t = 1/5`, and `b = 3/m` (for `m = 0` there is no partner, and the term in `M` is 1). Then the term in `M` is `(m+3)/(4m+3)`, for `m = 0` too. Given `l = n+K`, `m` is a sum of `l` fair coins, so its mean is

    f(l)  =  2^{-l} sum_m binom(l,m) (m+3)/(4m+3).

Given `m >= 1`, the share of the `m` partners that are at distance 1 has mean `n/l`. So the mean of `b(m_1 + 8m_2/3)` is

    g(n,K)  =  3 (1 - 2^{-l}) (n + 8K/3)/l.

**The law of (n,K).** With `x = (1+2t)^{-1/2}` for the chance that a neighbour is not yet in `𝓡` at time `t`, all integrals are elementary. Put

    J_1 = 2 - sqrt(3)                               = 0.267949
    J_2 = 3 - 4/sqrt(3) - (log 3)/2                 = 0.141293
    J_3 = 2 - 5/sqrt(3) + (sqrt(3)/2) log 3         = 0.064675
    J_4 = 8/3 - 8/(3 sqrt(3)) - log 3               = 0.028454
    q(z) = J_1 z + sqrt(3) J_2 z² + J_3 z³.

Then `P(n,K) = binom(4,n) J_n` times the coefficient of `z^K` in `q(z)^{4-n}`. A neighbour outside `𝓡` has itself a neighbour in `𝓡`, so `K >= 4-n` and `l >= 4`.

| l | f(l) | P(n,K), with g(n,K) in brackets |
|---|---|---|
| 4 | .49884 | (1,3) .020619 [6.328], (2,2) .060866 [5.156], (3,1) .069318 [3.984], (4,0) .028454 [2.813] |
| 5 | .45602 | (1,4) .056496 [6.781], (2,3) .111182 [5.813], (3,2) .063310 [4.844] |
| 6 | .42490 | (1,5) .066530 [7.055], (2,4) .080155 [6.234], (3,3) .016731 [5.414] |
| 7 | .40157 | (1,6) .042982 [7.229], (2,5) .026836 [6.520] |
| 8 | .38357 | (1,7) .016058 [7.346], (2,6) .003546 [6.724] |
| 9 | .36934 | (1,8) .003291 [7.430] |
| 10 | .35783 | (1,9) .000290 [7.493] |

Two checks: the sum of `P` is `2/3`, and the sum of `(1+n/4)P` is 1.

**The numbers.** `κ_0 = 0.14928`, `Π = 0.90048`, `Λ = 7.13795`, `M = 0.45434`, `Γ = 5.6076`. So

    C(0)  =  0.1944.

## 3. The condition

As in [C], section 4, we need `θ(y) < C(v)` for all layers with `v < u_c`; for the others `θ = 0`, and `L >= kλ_2/20` from [T] is enough. With `κ = ΠΓ(1-M)/(Λ + ΠΓM) = 0.2921` we have

    C(v)  =  C(0)(1-v)/(1+κv)  >=  C(0)(1 - (1+κ)v),

because `(1+κv)(1-(1+κ)v) = 1 - v - κ(1+κ)v²`. The right side is linear in `v`, and `θ` is convex. So the two ends are enough:

* `v = 0`: `θ = 0.1862 < 0.1944`.
* `v = u_c`: `θ = 0`, and `(1+κ)u_c = 0.583 < 1`.

The end of the proof is [C], section 5. ∎
