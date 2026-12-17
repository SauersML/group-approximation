---
rg: 2
id: a-full-deck-on-cubic-graphs-mixes-abruptly-proof
kind: route
title: "Two copies of a card with the same surroundings separate at a rate that can be computed, and the last cards are paid for by an energy bound from a largest cut of the graph"
target: a-full-deck-on-cubic-graphs-mixes-abruptly
requires: [a-deck-with-a-fixed-share-of-blanks-has-cutoff, a-deck-with-blanks-on-random-regular-graphs-has-cutoff, k-cards-cost-a-twentieth-of-k-free-cards-on-every-network, a-largest-cut-bounds-the-energy-on-cubic-graphs]
---

**Setting.** `P = 1/3` on the links of a connected cubic graph with `N` places, `N -> infinity`. All eigenvalues of `P` except one eigenvalue 1 are at most `2 sqrt(2)/3 + o(1)`. Nothing is asked of the smallest eigenvalue, so the graphs may be bipartite: the time is continuous, and below only the gap and the trees around most places are used. `λ_2 = 1 - 2 sqrt(2)/3 = 0.05719` is the gap of one card up to `o(1)`, and `V = 2λ_2`. The terms `o(1)` are left out below; all inequalities that matter are strict. By the page on decks with blanks, which quotes Abért, Glasner and Virág for this, all but `o(N)` places of such a graph have a tree around them, up to any fixed distance. [D] and [E] both need this. Layer `k` consists of the shapes with `k` boxes below the first row. We write `y = k/N` and `v = 1-y`.

We quote:

* **[D]**, `a-deck-with-a-fixed-share-of-blanks-cutoff-proof`, sections 1 to 4, 6 and 7. Sections 1 and 2 here replace its section 5.
* **[T]**, `k-cards-cost-a-twentieth-of-k-free-cards-on-every-network`: `L >= kλ_2/20` on layer `k`.
* **[E]**, `a-largest-cut-bounds-the-energy-on-cubic-graphs`: on layer `k` with `v <= 2/5`, up to `o(N)`,

      L  >=  c_0 (1 - 5v/2) λ_2 N,        c_0 = (11/24) / ( (2 + 9λ_2/2)^{1/2} + (5λ_2/3)^{1/2} )²  =  0.1397.

## 1. Two copies of a card, at any rate

As in [D], section 5: the infinite 3-regular tree, the card at `o`, every other place blocked with probability `1-u`, independently (product measure `π`). `V_u(t)` is the chance that two copies of the card with the same blockers are together at time `t`. `G >= 0` is minus the generator of the blockers seen from the pair, and `φ` is the number of free neighbours of `o`, divided by 3.

For `0 <= r <= V` let `R = R(r)` be the smaller root of `2R² - 3(1 - r/2)R + 1 = 0`, and `a(r) = 2(1-R)`. Put

    u(r) = r + r/a(r).

`R` grows from `1/2` to `1/sqrt(2)`, so `a` falls, and `u(r)` grows from 0 to `u_c = u(V) = 0.3096`. Let `ρ(u)` be the inverse function for `u <= u_c`, and `ρ(u) = V` for `u >= u_c`.

**Lemma 1.** For every `ε > 0` there is a `C` with `V_u(t) <= C e^{-(ρ(u)-ε)t}` for all `t >= 0` and all `u` in `[0,1]`.

*Proof.* If `r = ρ(u) - ε <= 0` there is nothing to show. Otherwise we follow [D] with the rate `r` in place of `2λ_2`.

*Apart.* Two copies at different places are independent walks until they meet, whatever the blockers do. If they are neighbours, then steps come at rate 2, and their distance falls with probability 1/3 and grows with probability 2/3. So `E e^{rτ}` for the time `τ` until they meet solves `(2-r)R = 2(1/3 + 2R²/3)`. It is finite for `r <= V` and equal to the smaller root `R(r)`.

*Together.* They separate at rate `2φ`. The kernel `Q` "separate, meet again", with weight `e^{rτ}`, is symmetric for `π` and has row sums `2Rφ`, so `Q <= 2Rφ` as a form. By the network bound at the end of [D], section 5, which holds for every number `a > 0` in place of `2(1-R)` there,

    G + aφ  >=  u a/(1+a)      for d = 3.

As `a(r) >= a(ρ(u))` and `a/(1+a)` grows with `a`, the right side at `a = a(r)` is at least `ρ(u)`: for `u <= u_c` because `u(ρ) = ρ(1+a)/a`, for `u > u_c` because it grows with `u`. So with `A = G + 2φ - r` we have `A - 2Rφ >= ε`. As `φ <= 1`, also `2Rφ <= A/(1 + ε/(2R))`. So the series over the number of separations converges, and

    integral of e^{rt} V_u(t) dt  =  <1, (A - Q)^{-1} 1>  <=  1/ε.

As `V_u(t+1) >= cV_u(t)`, the claim follows. ∎

## 2. The first half of the time

Let `s = (1+δ) (log N)/(2λ_2)`. Run [D], sections 1 to 4, up to time `s`, but let each class of cards have its own rate in place of `2λ_2` in the definition of "untypical": the rate `ρ(u) - 2ε`, or 0 if this is negative, where `1-u` is the density of the cards of the earlier classes. Five remarks:

* The lemma on one window holds with `A = Cb e^{4εb} e^{-ρb}`. Indeed, if the two copies first meet in `[j,j+1)`, the exponent is `-(ρ-3ε)(b-j-1) + εb - 2λ_2(j+1)`, and this is at most `4εb - ρb`, because `ρ <= 2λ_2`.
* A card is seldom untypical in equilibrium. "Untypical" now means that for some whole `0 <= j < b` the chance `K` of [D], section 1, is above `e^{-(ρ-3ε)(b-j) + εb}`. The mean of `K` is at most `V_u(b-j) <= C e^{-(ρ-ε)(b-j)}` by Lemma 1. So by Markov's inequality this has for each `j` a chance of at most

      C e^{-(ρ-ε)(b-j)} e^{(ρ-3ε)(b-j) - εb}  =  C e^{-2ε(b-j) - εb},

  together at most `Cb e^{-εb}`, with one `C` for all `u`. The count of bad windows in [D], section 4, uses nothing else from its section 5. The restriction on the density of the earlier cards is used in that section 5 only.
* Within a class the rate hardly changes: `r/a(r)` grows, so `u'(r) >= 1`, and `ρ` has slope at most 1. With `m` classes it changes by at most `1/m` within one of them. So the sum of the rates over the cards of `S` is `N` times an integral of `ρ`, up to an error of `N/m`.
* The number `κ` in [D], section 3, is chosen for the smallest `A`, and the bound `D` of the local terms is taken with the smallest `A` too.
* In the classes with rate 0 no path is called untypical. They are left out of the linear sum in [D], section 3, and we only use that their `W_i` do not increase.

A card with `W_i` above `C/N` loses `ρ(u)s` in `log W_i`, up to small errors. So outside an event of probability `N^{-cN}`, for all sets `S` of `k = yN` cards at once,

    prod_{i in S} W_i  <=  N^{-k + θ(y)N + ε'N},        θ(y) = integral over [1-y,1] of (1 - ρ(u)/V) du.       (1)

## 3. The value of θ

`θ` is convex in `y`, because `ρ` does not fall, and it vanishes for `y <= 1-u_c`. At `y = 1`, by the areas on both sides of the curve,

    θ(1) = integral over [0,u_c] of (1 - ρ(u)/V) du  =  (1/V) integral over [0,V] of u(r) dr.

From the equation for `R` we get `r = 2(1-R)(2R-1)/(3R)`, so `r/a(r) = (2R-1)/(3R)` and `dr = (2/3)(1/R² - 2) dR`. So

    θ(1)  =  λ_2 + (1/V)(2/9) [ -2/R - 4R + 1/(2R²) + 2 log R ]  between R = 1/2 and R = 1/sqrt(2)
          =  λ_2 + (5 - 4 sqrt(2) + log 2)/(9 λ_2)  =  0.05719 + 0.07051  =  0.1277.

## 4. The condition

In the second half of the time, again of length `s`, layer `k` falls in the squared norm by the factor `N^{-(1+δ)L_k/λ_2}`, where `L_k` is a lower bound of `L` there. By [D], section 6, with this in place of `kλ_2/20`, all layers `k >= ρ_0 N` disappear if

    θ(y) N  <  L_k/λ_2 - (a fixed positive multiple of N)        for all y >= ρ_0.                          (2)

* For `y <= 1-u_c` the left side is 0, and `L_k >= kλ_2/20` by [T].
* For `v = 1-y` between 0 and `u_c < 2/5` the right side is `c_0(1 - 5v/2)N` by [E]. This is linear in `v`, and `θ` is convex. So the two ends are enough: `0.1277 < 0.1397` at `v = 0`, and `0 < 0.0316` at `v = u_c`.

## 5. End of the proof

*Upper half.* The layers `k >= ρ_0 N` disappear by section 4. For the layers `1 <= k <= ρ_0 N` and for the rare event the argument is that of [D], section 6, word for word. So the total variation distance at time `2s = (1+δ) t_rel log N` tends to 0, from every start.

*Lower half.* As in [D], section 7: make all but a small fixed share of the cards blank. This does not increase the distance from uniform, and for the deck with blanks the distance at time `(1-δ) t_rel log N` tends to 1 from almost all starts. For the full deck the distance is the same from every start, since one may rename the cards. ∎
