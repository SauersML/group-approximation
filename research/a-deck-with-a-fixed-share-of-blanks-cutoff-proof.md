---
rg: 2
id: a-deck-with-a-fixed-share-of-blanks-cutoff-proof
kind: route
title: "Follow the cards one by one, punish a card whenever its surroundings are unusual, and let two copies of the same card separate: then every set of cards is spread out after half of the time"
target: a-deck-with-a-fixed-share-of-blanks-has-cutoff
requires: [a-deck-with-blanks-on-random-regular-graphs-has-cutoff, k-cards-cost-a-twentieth-of-k-free-cards-on-every-network]
---

**Setting.** `d >= 3` is fixed. The graphs are connected, `d`-regular and close to Ramanujan, and `N -> infinity`. Each link rings at rate `1/d`, and then the two cards at its ends change places. `λ_2` is the gap of one card, `-L` the generator of the deck, `p_t` the law of one card. By the page on decks with blanks these graphs look like a tree around most places, and `L >= (1-η) k λ_2` on the layers `1 <= k <= ρ_0(η) N`. A layer `k` is the sum of the shapes with `k` boxes below the first row. Let `y_* = (d+2)/(d(1+sqrt(d-1)))`, `e_0, δ > 0`, let `K <= (y_*-e_0)N` cards be different ("real") and all others blank, and `s = (1+δ) log N/(2λ_2)`. We show that the deck is mixed at time `2s`: sections 1 to 5 use the first half of the time, section 6 the second.

`S` is a set of `k <= K` real cards in a fixed order. `env_i` is the collection of the paths of the first `i-1` cards of `S`. Given `env_i`, card `i` is a walker: the rings between it and an earlier card carry it along, and to each neighbouring place without an earlier card it goes by a clock of its own, at rate `1/d`. Its transition law `K_{t,t'}(x,y)` has row and column sums at most 1. Time is cut into `n = s/b` windows of length `b`. The constants are chosen in the order `ε, b, κ, M, r, m, T_0, d_1, b_1, R_1`, and `N` last. `c` and `C` are positive numbers that do not depend on `N`; `B_r(x)` is a ball.

## 1. Killed laws

Let card `i` be at `x` at the start `s_w` of a window. The window is *bad* for card `i` in three cases.

* *Load:* `sum_{j<i} w_j(x) > M`, where `w_j = q_j²/W_j` at time `s_w`, with `q_j` and `W_j` from below.
* *Far:* the card leaves `B_r(x)` during the window.
* *Untypical:* for some whole `0 <= j < b` the chance `K_{s_w+j, s_w+b}` from its place at `s_w+j` to its place at `s_w+b` is above `exp(-(2λ_2-ε)(b-j) + εb)`. Here and below `K` counts only paths that stay in `B_r(x)`.

All three can be read off from `env_i` and the path of card `i`. Let `bad_i` be the number of bad windows of card `i` so far, and

    q_i(y) = E[ exp(-κ bad_i) 1(card i is at y) | env_i ],      W_i = sum_y q_i(y)².

`W_i` never increases.

*Product bound.* Let `H_i(y_1,...,y_i)` be the mean of the product of `W_j^{-1/2} exp(-κ bad_j) 1(card j is at y_j)` over `j <= i`. Given `env_i`, all factors with `j < i` and `W_i` are known. So by Minkowski's inequality `sum_{y_i} H_i² <= H_{i-1}²`, and the sum of `H_k²` over all places is at most 1. If on an event `E_S` the product of the `W_i` is at most `V` and `sum bad_i <= B`, then

    sum_y P( the cards of S are at y, E_S )²  <=  V exp(2κB).                                            (1)

## 2. One card in one window

**Lemma.** Let `K^t` be the part of `K_{0,b}` on paths that are neither far nor untypical. For every arrangement of the earlier cards at time 0 and every `g >= 0` with sum at most 1

    E |g K^t|²  <=  A |g|² + C_b/N,      A = C b exp(4εb) exp(-2λ_2 b).                                   (2)

*Proof.* Let two copies `Z, Z'` of the card start from `g` and be independent given `env_i`. The left side is the chance that they end at the same place and neither path is far or untypical. Let them meet for the first time in `[j,j+1)`. Given `env_i` and both paths up to `j+1`, the chance that `Z'` ends at a given place without being far or untypical is at most `exp(-(2λ_2-ε)(b-j-1) + εb)`. Before the meeting each copy goes to each neighbouring place at rate `1/d`, by a clock of its own or carried by a ring, and different places use different clocks and rings. So until then they are exactly two independent walks. After the meeting both stand still up to `j+1` with a chance of at least `e^{-2}`. So the chance of a first meeting in `[j,j+1)` is at most `e² <g, p_{2(j+1)} g> <= e²( exp(-2λ_2(j+1)) |g|² + 1/N )`. Sum over `j`. ∎

## 3. All cards and all windows

Let `g_i` be `q_i` on the places where card `i` has no load. Then `sum_i g_i(x)²/W_i <= M+1` for every `x`. Choose `κ` with `(1+1/ε) exp(-2κ) = A`. In one window

    W_i(s_w+b) <= a_i W_i(s_w),      a_i = (1+ε) |g_i K_i^t|²/W_i + A.

As long as `W_i >= C_b/(AN)`, the mean `m_i` of `a_i` given the past lies in `[A,4A]`. We use `log a_i <= log m_i + (a_i - m_i)/m_i`, because the last term is linear in the `|g_i K_i^t|²`.

*Fluctuations.* Fix a subset `S'` of `S`. The sum of `(a_i-m_i)/m_i` over the cards of `S'` with `W_i >= C_b/(AN)` is `sum_y (Φ_y - mean)`, where `Φ_y` is the sum of `(1+ε) (g_i K_i^t)(y)²/(m_i W_i)`. By the Cauchy-Schwarz inequality, and since `K_i^t` moves nothing farther than `r`, always `Φ_y <= D = (2/A)|B_r|(M+1)`. Let `C_y` be the event that during the window a chain of rings leads from outside `B_{4r}(y)` into `B_{2r+1}(y)`. The kernels in `Φ_y` start at places `x` in `B_r(y)` and depend only on the earlier cards in `B_{r+1}(x)`: those next to `B_r(x)` matter too, because they decide how the walker leaves. So without `C_y` the value of `Φ_y` depends only on the past and on the rings near `B_{4r}(y)`. So `Φ'_y = Φ_y 1(not C_y)` and `1(C_y)` are local, and

    sum_y (Φ_y - mean)  <=  sum_y (Φ'_y - its mean)  +  D · #{y : C_y}.

Such a chain has at least `2r` rings. The chance of `C_y` is at most `C|B_{4r}|(Cb)^{2r}/(2r)!`, so for large `r` it is small against `1/D`. Colour the places so that places of the same colour are farther apart than `8r+2`. Hoeffding's inequality for each colour gives: given the past, the left side is above `εbN` with a chance of at most `exp(-cN)`. Call such a window exceptional for `S'`. There are more than `εn` of them with a chance of at most `2^n exp(-cεnN) = N^{-c'N}`. This is small also after summing over the at most `2^N` sets `S'` and the at most `2^N` sets `S`.

*Result.* Let `S'` be the set of cards with `W_i >= C_b/(AN)` up to the end. In each window that is not exceptional each of them loses `log(1/(4A)) >= (2λ_2-5ε)b`, up to a total error of `εbN`. In exceptional windows we use that `W_i` does not increase. The other cards have `W_i <= C/N`. Since `2λ_2 s = (1+δ) log N`, for small `ε`

    product of all W_i  <=  N^{-k + ε'N},      outside probability N^{-cN}, for all S at once.             (3)

Here and below `ε', ε''` can be made as small as we like.

## 4. Few cards are bad

**Claim.** `sum_i bad_i <= ε'' N n`, outside probability `N^{-cN}`, for all `S` at once.

*Load.* `sum_x sum_j w_j(x) <= k`. So at most `N/M` places have a load above `M`, each with one card.

*Untypical or far.* Divide `S` into `m` classes of consecutive cards. For a class let `η(z) = 1` if a card of an earlier class is at `z`, and let `u` be 1 minus the mean of `η`; so `u >= 1-y_*+e_0`. Call a time `t` regular if `sum_x ( p_{b_1-T_0} η_t(x) - (1-u) )² <= d_1 N` for all classes, and also with all cards of `S` in place of the cards of the earlier classes. So the density of every class is under control, that of the last one too.

(a) *Irregular times are rare.* Start from any arrangement at time `t-b_1`. The mean of `p_{b_1-T_0} η_t(x)` is within `exp(-λ_2 b_1) sqrt N` of `1-u` in the square norm. Places filled with cards of the earlier classes are negatively correlated, so the variances have together at most the trace of `p_{2(b_1-T_0)}`, which is at most `1 + N exp(-2λ_2(b_1-T_0))`. So the mean of the sum is below `d_1N/4` for large `b_1`. Cut the influence off at distance `R_1` and colour the places as in section 3: given the past before `t-b_1`, the time `t` is irregular with a chance of at most `exp(-cN)`.

(b) *Local picture.* Let `t` be regular. We claim: for all but a small share of the places `x` the kinds of the cards in `B_{4r}(x)` at time `t+b_1` (this class, an earlier class, neither) are nearly independent with the right densities. Follow the cards at these places back in time from `t+b_1` to `t`. They are walkers that change places when they are neighbours. After the time `T_0` they are far apart, and up to a small probability they never become neighbours again, because the graph looks like a tree around most places. So from then on they are independent walks, and the chance of a given picture is, up to a small error, the mean of a product of the numbers `p_{b_1-T_0} η_t` at their places at that moment. By regularity these numbers are close to the densities: for `h = p_{b_1-T_0} η_t - (1-u)` we have `sum_x p_{T_0}|h|(x) = sum_x |h(x)| <= sqrt(d_1) N`.

(c) *Count.* Take a card `i` that is at `x` at time `t+b_1`. Suppose that no other card of its class is in `B_{4r}(x)` and that no chain of rings leads from outside `B_{4r}(x)` into `B_{2r}(x)` in the window. Then its kernel, which depends only on what happens in `B_{r+1}(x)`, is the kernel for the blockers "all cards of earlier classes". The first condition fails with a chance of at most `C|B_{4r}|/m`, the second with a small one, and a card is far with a small chance, since `r` is large. By (b) and section 5 the mean number of cards for which this window is far or untypical is therefore at most `ε''N/4`. Say that there is a chain near `x` if during `[t, t+b_1+b]` a chain of rings leads from outside `B_{R_1}(x)` into `B_{4r}(x)`; for large `R_1` this has a small chance. Given the arrangement at time `t`, "far or untypical, and no chain near `x`" and "a chain near `x`" are local events. By colouring, more than `ε''N/2` such cards have a chance of at most `exp(-cN)`.

(d) *All windows.* Divide the windows into finitely many groups in which any two are farther apart than `3b_1`. As in section 3, more than `εn` exceptional windows have a chance of at most `N^{-c'N}`. The windows before time `2b_1` add at most `2b_1 N`, which is small against `Nn`. ∎

## 5. In equilibrium a card is seldom untypical

Take the infinite `d`-regular tree, the card at the place `o`, and all other places blocked independently with probability `1-u`, where `u >= 1-y_*+e_0`. The blockers seen from the card are stationary, so each whole `j` in the definition of "untypical" may be treated as time 0. In this section `λ_2` stands for the gap `1 - 2 sqrt(d-1)/d` of the tree. The gap of the graphs differs from it by `o(1)` (assumption and Alon-Boppana). As `b` is fixed, the factors `exp(-2λ_2 t)`, `t <= b`, for the two gaps differ by a factor that tends to 1, so it does not matter which of them is used in "untypical". Let

    V(t) = E K_{0,t}(Z_0,Z_t) = the chance that two copies of the card with the same blockers are together at time t.

**Claim.** `V(t) <= C exp(-2λ_2 t)`, with one `C` for all these `u`.

By Markov's inequality "untypical" then has a chance of at most `C b exp(-εb)`, which is small for large `b`.

*Apart.* As in section 2, two copies at different places are independent walks until they meet. If they are neighbours, the time `τ` until they meet satisfies `E exp(2λ_2 τ) = 1/sqrt(d-1) =: R`, whatever the blockers do.

*Together.* They separate at rate `2φ`, where `φ` is the number of free neighbouring places divided by `d`. Let `G >= 0` be minus the generator of the blockers seen from the pair; it is symmetric in `L²(π)`, `π` the product measure. The kernel "separate, meet again", with weight `exp(2λ_2 τ)`, is symmetric for the measure `2φπ`, because the flow over a free link is the same in both directions and the tree is unimodular. Its row sums are `R`, so its norm is at most `R`. Summing over the number of separations, we see that the integral of `exp(2λ_2 t) V(t)` is finite if, for some `g_0 > 0`,

    G + 2(1-R) φ  >=  2λ_2 + g_0.                                                                        (4)

It is bounded in terms of `g_0`. As `V(t+1) >= cV(t)`, this proves the claim.

*Proof of (4).* Let `f` have norm 1 in `L²(π)`, and `v_z` be the probability that `z` is free under the measure `f²π`. For a link `yz` away from the pair, the form of the exchange at this link is at least the square of the difference of the roots of `Prob(y blocked, z free)` and `Prob(y free, z blocked)`. These two numbers differ by `v_z - v_y` and are at most `v_z` and `v_y`. So the form is at least `(sqrt v_z - sqrt v_y)²`. The moves of the pair itself add something `>= 0`. With `w = sqrt v` and `a = 2(1-R)`

    <f, (G + aφ) f>  >=  (1/d) ( a sum_{z next to o} w_z² + sum over links yz away from o of (w_y - w_z)² ),      w -> sqrt u far away.

This is an electrical network. A branch at `o` has conductance `d-2` to infinity, so the smallest value is `u a(d-2)/(a+d-2)`. It is above `2λ_2` exactly for `u > 1-y_*`, and it grows with `u`. ∎

## 6. From sets of cards to the deck

Label the blanks at random. Let `f` be the density of the deck at time `s`, `E` the intersection of the events of sections 3 and 4 for all `S`, and `g` the density of the part on `E`. Then `P(E^c) <= N^{-cN}`. Only layers `k <= K` occur in `f` and `g`. For a set `T` of `k` cards let `E_T` be the mean over all orders of the other cards. By (1), (3) and section 4, `|E_T g|² <= N^{ε'''N}` for every set `T` of real cards. If `T` contains blanks, the bound gets worse by a factor of at most `2^N`, because the blanks are labelled at random.

*Layers `ρ_0 N < k <= K`.* The sum of `E_T` over all `k`-sets `T` commutes with all permutations. On a shape with `k` boxes below the first row it is `binom(N,k)` times the number of standard tableaux of these `k` boxes, divided by the number of standard tableaux of the shape, and this is at least 1. So the part `P_k g` in layer `k` has `|P_k g|² <= sum_T |E_T g|² <= 4^N N^{ε'''N}`. In the second half of the time it falls by the factor `exp(-2s · kλ_2/20) <= N^{-ρ_0 N/20}`. For `ε''' < ρ_0/20` the sum of these layers tends to 0.

*Layers `1 <= k <= ρ_0 N`.* Let `P_small` be the projection on them, and let `ρ_0` belong to an `η` with `(1+δ)(1-η) > 1`. Layer `k` of a point mass has at time 0 a square norm of at most `(eN²/k)^k`. So `P_small` of the deck itself tends to 0 at time `2s`. The part `f-g` is a mixture of point masses at time `s`, of mass `P(E^c)`. At time `2s` its small layers have a norm of at most `P(E^c)` times the root of `sum_k (eN^{2-(1+δ)(1-η)}/k)^k`. This sum need not be small, but it is at most `exp(N)`, and `P(E^c) <= N^{-cN}` beats it.

So at time `2s` the density that comes from `g` is within `o(1)` of 1 in the square norm, and `f-g` has mass `o(1)`. The total variation distance tends to 0. ∎

## 7. Lower half

Make all but `ρN` of the real cards blank, with a small fixed `ρ` (or none, if there are fewer real cards). This does not increase the distance from uniform. By the lower half on the page of decks with blanks, with all coloured cards different, the distance at time `(1-δ) log N/λ_2` still tends to 1 from almost all starts. ∎
