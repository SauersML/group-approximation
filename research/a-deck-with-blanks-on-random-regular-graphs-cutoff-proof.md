---
rg: 2
id: a-deck-with-blanks-on-random-regular-graphs-cutoff-proof
kind: route
title: "Cut the Green function off in space, at a neighbourhood of the other cards, instead of in time: then k cards keep the full energy k times the gap, up to a positive density"
target: a-deck-with-blanks-on-random-regular-graphs-has-cutoff
requires: [exclusion-on-expanders-has-cutoff, most-two-colour-patterns-on-expanders-mix-abruptly, number-of-colours-sets-the-cutoff-time-on-expanders, every-network-mixes-a-deck-in-log-n-relaxation-times]
---

**Notation** as on the proof pages of `exclusion-on-expanders-has-cutoff` and `number-of-colours-sets-the-cutoff-time-on-expanders`: `P` is symmetric, stochastic and irreducible on `N` places, its nonzero entries off the diagonal are at least `p_0`, its gap is `λ_2 >= γ`, `L = sum_{x<y} P(x,y)(1 - τ_xy)`, `p_s = exp(s(P-1))`, `M(t) = exp(-2λ_2 t) + ... + exp(-2λ_N t)`. Neighbours are different places with `P(x,y) > 0`, `dist` is the graph distance, `B(x,R)` the ball, and `V_R` the largest number of places in a ball of radius `R`; it is bounded in terms of `p_0` and `R`. A place is *`ℓ`-good* if its ball of radius `ℓ` contains no cycle; all pairs of neighbours in the ball count as edges. Let `β_ℓ` be the number of places that are not `ℓ`-good.

## 1. The energy

**Proposition.** Let `0 < η < 1`. There are `ρ_0 > 0`, `ρ_1 > 0` and `ℓ`, depending on `η, p_0, γ` only, such that `β_ℓ <= ρ_1 N` implies

    L  >=  (1-η) k λ_2       on every shape with k boxes below the first row, for all 1 <= k <= ρ_0 N.

*Proof.* Let `f(x_1,...,x_k)` be a function of `k` different places in the layer `k`: its sum over the free places of one card is 0, for all places of the other cards. We drop the terms in which two of the `k` cards change places, so `<f,Lf>` is at least

    (1/2) sum_X sum_i sum_{y not in X} P(x_i,y) ( f(X) - f(X^{i->y}) )².

For card `i` let `B` be the set of the places of the other cards. All constants below are chosen in the order `ε, S, e, R, ζ, ℓ`, and then `ρ_0` and `ρ_1`. Put `ε = η/4`, `λ = (1-ε)λ_2` and `ϑ = εγ/2`. For `k = 1` no card has others nearby, and steps 3 to 5 are empty. For `k >= 2` we have `N >= 2/ρ_0 > 1/ε`, and so `λ <= (1-ε)N/(N-1) < 1`.

**Steps 1 and 2 are as before.** Let `r = dist(x_i,B)`, `θ(r) = 0` for `r <= 1`, `θ(r) = π/2` for `r >= S`, linear in between, `φ_i = sin θ(r)`, `ψ_i = cos θ(r)`. Then `<f,Lf> >= E_1 + E_2 - (π²/(8(S-1)²)) k|f|²`, where `E_1`, `E_2` are the sum above with `φ_i f` and with `ψ_i f`, and

    E_1  >=  λ_2 sum_X f(X)² sum_i φ_i(X)²  -  λ_2 (k V_S/N) k |f|².

**Step 3: a Green function in a domain.** Let `R > S`. Let `Y` be the set of all places at distance at most `R+1` from a place that is not `ℓ`-good. For a set `B` of places let `U = U(B)` be the union of `Y` and of the set of all places at distance at most `R` from `B`. The set `Y` is the same for all `B`; it makes sure that short cycles do no harm in step 5. `U` has at most `k V_R + β_ℓ V_{R+1}` places. A function `h` that vanishes outside `U` satisfies

    <h,(1-P)h>  >=  λ_2 ( |h|² - (sum h)²/N )  >=  λ_2 (1 - |U|/N) |h|².

So if `ρ_0 V_R <= ε/4` and `ρ_1 V_{R+1} <= ε/4`, the walk killed outside `U` has its smallest eigenvalue at least `(1-ε/2)λ_2 >= λ + ϑ`. Its heat kernel `p^U_s` is at most `exp(-(λ+ϑ)s)`, and

    G_U(v,v')  =  ∫_0^∞ e^{λs} p^U_s(v,v') ds

is finite, symmetric, and at most `1/ϑ`. Also `G_U(v,v) >= 1`, because `p^U_s(v,v) >= e^{-s}` and `λ < 1`. Let `w_B(v)` be the sum of `G_U(v,b)` over `b` in `B`, and 0 outside `U`. In `U` we have `(1-P)w_B = λ w_B + 1_B`. There is no error term, and nothing is cut off in time.

**Step 4: cards with others nearby.** If `ψ_i(X)` is not 0, then `x = x_i` has distance less than `S` from `B`, so `x` and its neighbours have distance at most `S < R` from `B`. The shortest paths from them to `B` stay in `U(B)`, and `w_B > 0` there. When card `i` moves, `B` and `U(B)` stay. As before, by `(u-v)² >= u²(1-w'/w) + v²(1-w/w')`,

    E_2  >=  sum_X f(X)² sum_i ψ_i(X)² Λ_i(X),      Λ_i(X)  =  λ + sum_{y in B} P(x,y) ( w_B(y)/w_B(x) - 1 ).

**Step 5: neighbouring cards.** Let `x = x_i` and `y = x_j` be neighbours and `Z` the set of the places of the other `k-2` cards. Then `ψ_i = ψ_j = 1`. Let `U_1 = U(Z ∪ y)` and `U_2 = U(Z ∪ x)`, `w_1 = w_{Z ∪ y}` (for card `i`) and `w_2 = w_{Z ∪ x}` (for card `j`). The pair contributes `P(x,y)(ω + ω' - 2)` with

    ω = w_1(y)/w_1(x),      ω' = w_2(x)/w_2(y).

*Claim: for every `e > 0` we can choose `R` and then `ℓ` so that always `ωω' >= 1-e`.* Then `ω + ω' - 2 >= 2 sqrt(1-e) - 2 >= -2e`, and all pairs in `X` together cost at most `ke`.

*Weights of paths.* The weight of a set of paths of the walk is the integral of `e^{λ·time}` over it. All paths below stay in `U_1` or in `U_2`.

(W) *First visits to a place `v'`, from `v`, along paths with at least `n` steps have weight at most `e_n = min over u of ( e^u Prob(Poisson(u) >= n) + e^{-ϑu}/ϑ )`, and `e_n -> 0`. This holds also if the walk is killed at further places, because that only removes paths. The number `e_n` depends on `ϑ` and `n` only.* If the visit is before time `u`, the walk has made `n` steps before time `u`. If it is later: by the strong Markov property its weight times `G_U(v',v') >= 1` is at most the integral of `e^{λs}p^U_s(v,v')` over `s > u`.

*The pieces.* For `m = 1, 2`, in the domain `U_m`:

* `p_m` is the weight of the first visits to `y` from `x`, and `q_m` of those to `x` from `y`. Both are at least `p_0`.
* `a_m` is the sum over `z` in `Z` of the Green function `G(x,z)` of the walk that is also killed at `y`. `b_m` is the same sum for `G(y,z)` and the walk killed at `x`.
* `c >= 1` is the Green function at `(y,y)` in `U_1` of the walk killed at `x`, and `c' >= 1` the one at `(x,x)` in `U_2` of the walk killed at `y`.

By the strong Markov property, with `b̂ = b_1 + c` and `â = a_2 + c'`,

    (1-p_1q_1) w_1(y) = b̂ + q_1 a_1,      (1-p_1q_1) w_1(x) = a_1 + p_1 b̂,
    (1-p_2q_2) w_2(x) = â + p_2 b_2,      (1-p_2q_2) w_2(y) = b_2 + q_2 â.

Here `1 - p_1q_1 = c/G_{U_1}(y,y) >= ϑ`.

*The two domains differ far away only, and only if `x` and `y` are both `ℓ`-good.* If `v` is in `U_2` and not in `U_1`, then `dist(v,x) = R`, `dist(v,y) = R+1` and `dist(v,Z) > R`. Also `v` is not in `Y`, so all places at distance at most `R+1` from `v` are `ℓ`-good, and `x` and `y` are among them. Let `D_x` be the set of these `v`, at most `V_R` many, and `D_y` the same with `x` and `y` exchanged.

*Equal domains.* If `D_x` and `D_y` are empty, for instance if `x` or `y` is not `ℓ`-good, then `U_1 = U_2`. The index `m` plays no role then, and the numerator of `ωω'` minus its denominator is `(1-pq)(b̂â - ab)`, up to the positive factor `(1-pq)^{-2}`. This is not negative, because `b̂ >= b` and `â >= a`. So `ωω' >= 1`. From now on let `x` and `y` be `ℓ`-good.

*Different domains.* Paths to `D_x` or `D_y` from `x` or `y` have at least `R` steps. So by (W) `|p_1 - p_2| <= 2 e_R` and `|q_1 - q_2| <= 2 e_R`. We take `R` so large that `e_R` is small against `p_0`, `ϑ²` and `e`.

*Where the tree is used.* Let `ℓ > R+1`. If `v` is in `D_x`, then in the tree `B(x,ℓ)` the places `v` and `y` lie in different branches at `x`. So a path from `y` to `v` (or back) that avoids `x` leaves this ball and has at least `ℓ` steps. The straight path from `x` to `v` has `R` steps, avoids `y` and stays in `U_2`. It has weight at least `p_0^R`.

*Comparison of `b_2` with `b_1`.* A path from `y` to `Z` in `U_2` that avoids `x` and never visits `D_x` stays in `U_1`, so these paths have weight at most `b_1`. The others have a first visit to some `v` in `D_x`; by (W) this has weight at most `e_ℓ`. From `v` on they reach `Z` either without `y`, or they come back to `y`, again with weight at most `e_ℓ`. Those without `y` have, for each `v`, weight at most `a_2 p_0^{-R}`, because the straight path from `x` to `v`, continued by them, is counted in `a_2`. Hence

    b_2  <=  b_1 + V_R e_ℓ ( a_2 p_0^{-R} + e_ℓ b_2 ).

`R` is fixed. For large `ℓ` this gives, with `ζ` as small as we like, and in the same way with `x` and `y` exchanged,

    b_2 <= (1+ζ)(b_1 + ζ a_2),      a_1 <= (1+ζ)(a_2 + ζ b_1).                                    (1)

*End of step 5.* Put `p = p_1`, `q = q_2`. The denominator of `ωω'` is `D = (a_1 + p b̂)(b_2 + q â)`. The numerator is at least `(1 - 2e_R/p_0)²` times `N' = (b̂ + q a_1)(â + p b_2)`. Multiplying out,

    N' - D  =  (1-pq) ( b̂ â - a_1 b_2 ),       0 < 1-pq <= 1.                                     (2)

The product `pq = p_1q_2` mixes the two domains. It is below 1 because `p_1 <= G_{U_1}(x,y) <= 1/ϑ`, so that `1 - p_1q_2 >= 1 - p_1q_1 - 2e_R/ϑ >= ϑ - 2e_R/ϑ > 0` for `e_R < ϑ²/2`. We show `a_1 b_2 <= (1 + 4 sqrt ζ) b̂ â + (8 sqrt ζ / p_0) D`. Since `D >= pq b̂â >= p_0² b̂â`, this proves the claim.

* If `b_2 > (1 + sqrt ζ) b_1`, then (1) gives `b_2 <= 4 sqrt ζ · a_2` for small `ζ`. So `a_1b_2 <= 4 sqrt ζ · a_1a_2`, and `D >= q a_1 a_2`.
* If `b_2 <= (1 + sqrt ζ) b_1`, then by (1) `a_1b_2 <= (1+ζ)(a_2b_2 + ζ b_1b_2) <= (1+ζ)(1 + sqrt ζ) a_2b_1 + (1+ζ) ζ b_1b_2`. Here `a_2b_1 <= b̂â` and `D >= p b_1b_2`.

**Step 6: sum.** Since `λ <= λ_2` and `φ_i² + ψ_i² = 1`,

    <f,Lf>  >=  k|f|² ( (1-η/4)λ_2 - λ_2 kV_S/N - e - π²/(8(S-1)²) ).

Choose `S` with `π²/(8(S-1)²) <= ηγ/4`, then `e = ηγ/8`, then `R`, `ζ` and `ℓ`, then `ρ_0 = η/(16 V_R)` and `ρ_1 = η/(16 V_{R+1})`. ∎

We say that a sequence of networks *looks like a tree around most places* if `β_ℓ = o(N)` for every fixed `ℓ`.

**Corollary.** Let `N -> infinity` with `p_0` and `γ` fixed, and let the networks look like a tree around most places. Then for every `η > 0` there is `ρ_0 > 0`, depending on `η, p_0, γ` only, such that for large `N`

    L  >=  (1-η) k λ_2      on every shape with k boxes below the first row, 1 <= k <= ρ_0 N.

**Ramanujan graphs.** Let `d >= 3` be fixed, and take connected `d`-regular graphs with `N -> infinity` whose second largest adjacency eigenvalue is at most `2 sqrt(d-1) + o(1)`. *They look like a tree around most places.* This follows from a theorem of M. Abért, Y. Glasner and B. Virág: an infinite `d`-regular unimodular random graph that is Ramanujan is a tree. Suppose that `β_ℓ >= cN` for some `ℓ`, some `c > 0` and infinitely many `N`. The graphs with a uniformly chosen root have a subsequence that converges locally to a unimodular random graph `Γ`; it is infinite and `d`-regular, and with probability at least `c` its root has a cycle within distance `ℓ`. The eigenvalue distributions converge to the mean spectral measure of `Γ` at the root. Only one eigenvalue is above `2 sqrt(d-1) + o(1)`, so this measure has no mass above `2 sqrt(d-1)`. By unimodularity the same holds almost surely at all places of `Γ`, so the spectrum of the adjacency operator of `Γ` is at most `2 sqrt(d-1)`. The operator has nonnegative entries, so its norm is the top of its spectrum. Hence `Γ` is Ramanujan and a tree, a contradiction. ∎

**Random regular graphs** are Ramanujan in this sense by Friedman's theorem. For them the claim is also elementary. Let `d >= 3` be fixed. If the ball of radius `ℓ` around a place has a cycle, it has one of length at most `2ℓ+1`. Each such cycle spoils at most `(2ℓ+1)V_ℓ` places. In a random `d`-regular graph the numbers of cycles of each fixed length converge in distribution (B. Bollobás, 1980; N. Wormald, 1981; quoted from memory). So `β_ℓ <= log N` with probability tending to 1, and the corollary applies. It applies as well when the shortest cycle gets longer and longer.

## 2. Upper half

Let the networks look like a tree around most places. Let all but `m <= ρ_* N` cards be blank, and let there be at most `q = N^{α+o(1)}` colours, `0 <= α <= 1`. Let `ρ_*` be the `ρ_0` of the corollary for `η = 1/4`. The pattern contains only shapes whose first row has at least `N-m` boxes, so only the layers `1 <= k <= m`. The part of layer `k` in the squared chi-squared distance is at time 0 at most `binom(N,k) q^k <= (e N^{1-κ+α+o(1)})^k`, `k = N^κ` (section 2 of the page on many colours; take blank as the smallest letter, then the rows below the first use only the `q` colours). Let `T = (1+δ)(1+α)/2 · t_rel log N`, `0 < δ < 1`. If the energy of the layer is at least `u k λ_2`, its part at time `T` is at most `(e N^{E+o(1)})^k` with `E = 1-κ+α - (1+δ)(1+α)u`.

* For `k <= ρ_0(δ/4) N` we have `u = 1-δ/4`, and `(1+δ)(1-δ/4) >= 1+δ/2`. So `E <= -δ/2`.
* For `ρ_0(δ/4) N < k <= ρ_* N` we have `1-κ -> 0` and `u = 3/4`. So `E <= α - (3/4)(1+α) + o(1) <= -1/2 + o(1)`.

The sum over `k` tends to 0. Zhu's theorem is not needed here. ∎

**A larger share of coloured cards.** If `λ_2 > 2/3`, the share of the coloured cards need not be small: the upper half holds for every `m <= ρN` with a fixed `ρ > 0`, if `ρ <= 3/2 - 1/λ_2` for all large `N`. On graphs close to Ramanujan `λ_2 > 2/3` means `d >= 35`. We use a bound of G. Alon (arXiv:2610.22151, Lemmas 5.3 and 5.4; it is stated there after Lemma 5.4). On every network and on every shape with `k` boxes below the first row

    L  >=  k ( λ_2 (2 - k/N) - 1 ).                                                              (4)

The proof is short. Extend `f` by 0 to all `k`-tuples of places. Each card then pays the full gap, together `k λ_2 |f|²`. The extension has added at most `|f|²` times the largest possible value of `sum_{i≠j} P(x_i,x_j)`. For a set `A` of `k` places this sum is at most `<1_A, P 1_A> <= (1-λ_2) k + λ_2 k²/N`. This gives (4). For `ρ_0(δ/4) N < k <= ρN` we have again `1-κ -> 0`, and (4) gives `u = 2 - ρ - 1/λ_2 >= 1/2`. So `E <= α - (1+δ)(1+α)/2 + o(1) <= -δ/2 + o(1)`. Smaller `k` are treated as before. ∎

**Without blank cards.** Let there be at most `N^{α+o(1)}` colours and no condition on blank cards, `0 <= α <= c_0/(1-c_0)`, where `L >= c_0 k λ_2` is Theorem 1.2 of H. Zhu, *Random walks versus the interchange process* (2026); it is stated there for each shape, with `c_0 = 1/89`. For `k <= ρ_0(δ/4) N` nothing changes. For all larger `k` we have `1-κ -> 0` and `u = c_0`, so `E <= α - (1+δ)(1+α)c_0 + o(1) <= -δc_0 + o(1)`, because `α <= (1+α)c_0`. So the pattern is mixed at the same time `T`. With `c_0 = 1/89` this covers `α <= 1/88`, and with `c_0 = 1/20` (`k-cards-cost-a-twentieth-of-k-free-cards-on-every-network`) it covers `α <= 1/19`. If at least half of the cards are blank, only layers with `k <= N/2` occur. For them Theorem 1.7 of Alon's paper has the better constant `c_0 = 1/(6 log 3) = 0.1517`, and the same computation covers `α <= 1/(6 log 3 - 1)`, which is about 0.178. ∎

## 3. Lower half

Let `P` be simple random walk on `d`-regular graphs with second largest adjacency eigenvalue at most `2 sqrt(d-1) + o(1)`. Let there be `q` colours with `n` cards each, `m = qn = ρN`, `N^{-o(1)} <= ρ <= 1/2`, `q = N^{α+o(1)}`, and let all other cards be blank. Let `C` be the start, `f_j = 1_j - n/N` for the set of the places of colour `j` in `C`, `h_j = p_t f_j`, `G = p_{2t} - 1/N`, and

    F = sum over all coloured cards of h_j(x)   (the card has colour j and is at x at time t),
    Q = sum_j <f_j, p_{2t} f_j> = sum_j |h_j|².

**In equilibrium** `F` has mean 0. Its variance is at most `(n/N)Q` from single places. Two places with the same colour contribute at most 0. Two different colours contribute `-(n²/(N(N-1))) (|sum_j h_j|² - Q) <= (n/N)Q`. Together at most `2(n/N)Q`.

**From `C`** the mean is `sum_j <p_t 1_j, h_j> = Q`. As on the page on many colours, `F` is the end of a martingale, and

    Var F  <=  2 ∫_0^t sum_{x,x'} P(x,x') sum_j sum_y p_s(x,y) 1_j(y) ( sum_z r(z) 1_j(z) )² ds,      r(z) = p_{2t-s}(x',z) - p_{2t-s}(x,z).

Average over all starts. The probability that `y` has colour `j` is `n/N`. Given this, the sum over `z` has mean at most `|r(y)|` in absolute value, and variance at most `(n/N) sum r²`. With `p_s(x,y) <= 1/N + exp(-λ_2 s)` and the sum over `j`, the average of `Var F` is at most

    2ρ ∫_0^t ( 2n/N + exp(-λ_2 s) ) sum_{m>=2} 2λ_m exp(-2λ_m(2t-s)) ds  <=  4ρ ( n/N + exp(-λ_2 t) ) M(t).

**The size of `Q`.** Its average over the starts is `qn(N-n)/(N(N-1)) M(t) >= ρM(t)/2`. For the variance we exchange the contents of two places `x, y`, with rate `1/N` for each pair; this chain has gap 1. `Q` changes only if at least one of the two is coloured, which has probability at most `2ρ`. The change is then at most, in absolute value, twice two sums of `(G(x,z) - G(y,z)) 1_j(z)` over `z` different from `x, y`, plus `|G(x,x) - G(y,y)|`. The last term appears if one of the two is blank. Given the contents of `x` and `y`, the mean square of each sum is at most `(2n/N) sum_z (G(x,z)-G(y,z))² + (G(x,x)-G(y,y))²`. Summed over the pairs, the first is `N` times `M(2t)`, and the second at most `N sum_x G(x,x)² <= N exp(-2λ_2 t) M(t)`. So with a number `C_0`

    Var Q  <=  C_0 ρ ( n/N + exp(-2λ_2 t) ) M(t).

**End.** By Chebyshev's inequality the total variation distance tends to 1 for all but a vanishing fraction of the starts, if `(n/N)/(ρM(t)) = 1/(qM(t)) -> 0` and `exp(-λ_2 t)/(ρM(t)) -> 0`. At `t = (1-δ)(1+α)/2 · t_rel log N` we have `exp(-2λ_2 t) = N^{-(1-δ)(1+α)}` and `M(t) >= N^{1-o(1)} exp(-2λ_2 t)`: by Serre's theorem (see `most-two-colour-patterns-on-expanders-mix-abruptly`) a positive share of the `λ_m` is below `λ_2 + u`, for every fixed `u > 0`, and `t` is of order `log N`. So `qM(t) >= N^{δ(1+α)-o(1)}` and `ρ exp(λ_2 t) M(t) >= N^{1-(1-δ)(1+α)/2-o(1)}`, and both tend to infinity. ∎

## 4. What is left of the full deck

Let the networks look like a tree around most places. Let all `N` cards be different, `T(δ) = (1+δ) t_rel log N`, and let `Z_k(t)` be the part of layer `k` in the squared chi-squared distance. Then `Z_k(0) <= (eN²/k)^k`. As in section 2 the sum of `Z_k(T(δ))` over `k <= ρ_* N` tends to 0. For `k > ρ_* N` we use Zhu's theorem, `L >= c_0 k λ_2`, for the time between `T(δ/2)` and `T(δ)`:

    sum_{k > ρ_*N} Z_k(T(δ))  <=  N^{-c_0 ρ_* δ N} · N! · Prob( the deck is in its first order at time 2T(δ/2) ).

So the full deck is mixed at time `T(δ)`, for every `δ > 0`, as soon as for every `δ > 0`

    Prob( the deck is in its first order at time 2T(δ) )  <=  N^{-(1-o(1))N}.                       (3)

Conversely, chi-squared mixing at `T(δ)` says that this probability is `(1+o(1))/N!`, so (3) is also necessary for it.

If `λ_2 > 2/3`, more layers can be done one by one: with (4) and `Z_k(0) <= (eN²/k)^k` the sum of `Z_k(T(δ))` tends to 0 also over `ρ_* N < k <= ρN`, for every fixed `ρ > 0` with `ρ <= 3/2 - 1/λ_2` for all large `N`.
