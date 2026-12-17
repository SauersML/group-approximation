---
rg: 2
id: exclusion-on-expanders-has-cutoff-proof
kind: route
title: "Separate the cards that are alone from the cards that have others nearby: the first pay the spectral gap by Poincaré's inequality, the second by a positive test function built from a truncated Green function"
target: exclusion-on-expanders-has-cutoff
requires: [most-two-colour-patterns-on-expanders-mix-abruptly, every-network-mixes-a-deck-in-log-n-relaxation-times]
---

**Notation.** `P` is symmetric, stochastic and irreducible on `N` places, its nonzero entries off the diagonal are at least `p_0`, and its gap is `λ_2 >= γ`. The trace of `1 - P` is at most `N`, so `λ_2 <= N/(N-1) <= 2`. Two different places are neighbours if `P(x,y) > 0`; each place has at most `1/p_0` neighbours, and `dist` is the graph distance. `L = sum_{x<y} P(x,y)(1 - τ_xy)`, `p_s = exp(s(P-1))`, and `p_s(x,B)` is the sum of `p_s(x,b)` over `b` in `B`. `S^k` is the irreducible representation with the shape `(N-k,k)`, `k <= N/2`. It is the space of functions `f` on the `k`-subsets `ω` of the places with

    sum_{x not in B} f(B ∪ x) = 0      for every set B of k-1 places.                    (1)

Norms are plain sums over `ω`. For `x` in `ω` and `y` outside let `ω^{xy}` be `ω` with `x` replaced by `y`. Then

    <f, L f>  =  (1/2) sum_ω sum_{x in ω, y not in ω} P(x,y) ( f(ω) - f(ω^{xy}) )².

## The energy of `k` cards

**Proposition.** Let `0 < c, η < 1`. There is `N_0`, depending on `c, η, p_0, γ` only, such that for `N >= N_0` and `1 <= k <= N^{1-c}`, with `κ = (log k)/(log N)`,

    L  >=  k λ_2 ( 2(1-κ)/(2-κ) - η )      on S^k.

*Proof.* Let `f` be in `S^k`.

**Step 1: cards that are alone, cards that are not.** Fix a whole number `R >= 2`. For `x` in `ω` let `r = dist(x, ω \ x)` (infinite if `k = 1`). Let `θ(r) = 0` for `r <= 1`, `θ(r) = π/2` for `r >= R`, linear in between, and `φ_x(ω) = sin θ(r)`, `ψ_x(ω) = cos θ(r)`. If `x` moves to a neighbour `y` and the other cards `B = ω \ x` stay, then `r` changes by at most 1, so `θ` changes by at most `π/(2(R-1))`. For numbers `u, v` and angles `θ, θ'`

    (u sin θ - v sin θ')² + (u cos θ - v cos θ')²  =  (u-v)² + 2uv(1 - cos(θ-θ'))  <=  (u-v)² + (θ-θ')² (u²+v²)/2.

So `<f,Lf> >= E_1 + E_2 - (π²/(8(R-1)²)) k |f|²`, where `E_1` and `E_2` are the same sums as for `<f,Lf>`, with `φ_x(ω) f(ω) - φ_y(ω^{xy}) f(ω^{xy})` and with `ψ_x(ω) f(ω) - ψ_y(ω^{xy}) f(ω^{xy})` in the bracket.

**Step 2: cards that are alone.** For a set `B` of `k-1` places let `h_B(x) = φ_x(B ∪ x) f(B ∪ x)` for `x` outside `B` and `h_B = 0` on `B`. If `x` is outside `B` and has a neighbour in `B`, then `h_B(x) = 0`. So `E_1` is the sum over `B` of the full energies `(1/2) sum_{x,y} P(x,y)(h_B(x)-h_B(y))²`, and each is at least `λ_2 ( sum h_B² - (sum h_B)²/N )`. By (1) the sum of `h_B` is minus the sum of `(1-φ_x) f(B ∪ x)`, and this has at most `kV` nonzero terms, where `V` is the largest number of places in a ball of radius `R`. By Cauchy-Schwarz, summing over `B`,

    E_1  >=  λ_2 sum_ω f(ω)² sum_{x in ω} φ_x(ω)²  -  λ_2 (kV/N) k |f|².

For `k = 1` this is all, since then `ψ = 0`. From now on `k >= 2`.

**Step 3: the truncated Green function.** Put `η_1 = min(η, c)/2`, `ε = κ/(2-κ) + η_1`, `λ = (1-ε)λ_2` and `λ_2 T = τ log N`, where `τ` is the middle between the numbers `κ/(2ε)` and `(1-κ)/(1-ε)`. Since `κ <= 1-c`, we have `κ/(2-κ) <= 1-c`, so `η_1 <= ε <= 1 - c/2`. The difference of the two numbers is

    (1-κ)/(1-ε) - κ/(2ε)  =  ( ε(2-κ) - κ )/(2ε(1-ε))  =  η_1(2-κ)/(2ε(1-ε))  >  0.

So the exponents `(1-ε)τ - (1-κ)` and `κ/2 - ετ` are `-η_1(2-κ)/(4ε)` and `-η_1(2-κ)/(4(1-ε))`, both at most `-η_1/4`. In other words, with `ν = N^{-η_1/4}`,

    (k/N) e^{λT} <= ν,      sqrt(k) e^{-ελ_2 T} <= ν.                                    (2)

Also `τ >= η_1` and `λ_2 <= 2`, so `T -> infinity` with `N`, uniformly in `k`. For all places `x, b` let

    g(x,b) = ∫_0^T e^{λs} p_s(x,b) ds.

We use the bounds `p_s(x,B) <= k/N + sqrt(k) e^{-λ_2 s}` for sets `B` of at most `k` places, and `p_s(x,y) <= 1/N + e^{-λ_2 s}`. With (2) they give, for every fixed `u >= 0` and large `N`:

* (a) `e^{λT} p_T(x,B) <= 2ν`, and the integral of `e^{λs} p_s(x,B)` over `T-u <= s <= T` is at most `e_1 = 2u e^{2u} ν`.
* (b) The integral of `e^{λs} p_s(x,y)` over `u <= s <= T` is at most `e_2 = 2ν/(cγ) + e^{-η_1 γ u}/(η_1 γ)`. In particular `g(x,y) <= 2/(η_1 γ)`.
* (c) If `dist(x,b) = j <= R-1`, then `g(x,b) >= ∫_0^1 e^{-s} (s^j/j!) p_0^j ds >= p_0^R/(e R!) =: c_R`. For neighbours `g(x,y) >= p_0/(2e)`.

**Step 4: cards with others nearby.** For a set `B` of `k-1` places and every place `x`, also in `B`, let `w_B(x)` be the sum of `g(x,b)` over `b` in `B`. Since `(u-v)² >= u²(1 - w'/w) + v²(1 - w/w')` for `w, w' > 0`,

    E_2  >=  sum_ω f(ω)² sum_{x in ω} ψ_x(ω)² Λ_x(ω),
    Λ_x(ω) = sum_{y not in ω} P(x,y) ( 1 - w_B(y)/w_B(x) ),   B = ω \ x.                (3)

Integration by parts gives `((1-P) g(·,b))(x) = λ g(x,b) - e^{λT} p_T(x,b)` for `x != b`. So for `x` outside `B`

    Λ_x(ω)  =  λ  -  e^{λT} p_T(x,B)/w_B(x)  +  sum_{y in B} P(x,y) ( w_B(y)/w_B(x) - 1 ).      (4)

If `ψ_x(ω) != 0`, some `b` in `B` has distance at most `R-1` from `x`. So by (a) and (c) the second term is at most `2ν/c_R`.

**Step 5: neighbouring cards.** Let `x, y` in `ω` be neighbours. Then `ψ_x(ω) = ψ_y(ω) = 1`, and in (3) the last sums of (4) contribute `P(x,y)(q + q' - 2)` for this pair, with

    q = (b + A_y)/(m + A_x),    q' = (a + A_x)/(m + A_y),
    a = g(x,x),   b = g(y,y),   m = g(x,y),

where `A_x` is the sum of `g(x,z)` over `z` in `ω` other than `x, y`, and `A_y` likewise. By Cauchy-Schwarz `m² <= ab`. We claim that, if `e_2 <= m/2`,

    q q'  >=  1 - e_3,      e_3 = 2 max(a,b) e_2/m² + e_1/m.                             (5)

*Proof of (5).* The numerator of `q q'` minus its denominator is

    (ab - m²) + A_x (b - m) + A_y (a - m).                                              (6)

If `a >= m` and `b >= m`, this is not negative. Both cannot be smaller than `m`. So let `a < m <= b`; the other case is the same with `x` and `y` exchanged. Let `σ` be the first time at which the walk from `x` is at `y`, and `H = E_x[ e^{λσ} ; σ <= u ]`. By the strong Markov property, for every place `z`,

    g(x,z)  >=  H ∫_0^{T-u} e^{λs} p_s(y,z) ds.

Summing over `z` and using (a), `A_x >= H (A_y - e_1)`. For `z = y` split at `σ <= u`: the part with `σ <= u` is at most `H b`, and in the other part the walk is at `y` only after time `u`. So by (b) `m <= H b + e_2`. Since `e_2 <= m/2`, this gives `H >= (m - e_2)/b > 0` and

    A_y  <=  A_x b/(m - e_2) + e_1  <=  A_x (b/m)(1 + 2e_2/m) + e_1.

Since `0 < m - a <= m`, (6) is at least

    (ab - m²) + A_x ( (b-m) - (m-a) b/m )  -  2b e_2 A_x/m  -  m e_1
      =  (ab - m²)(1 + A_x/m)  -  2b e_2 A_x/m  -  m e_1.

The first term is not negative. The denominator of `q q'` is at least `m(m + A_x)`. Dividing gives (5).

By (b) and (c) `a` and `b` are bounded above and `m` below by constants that depend on `η_1, γ, p_0` only. So `e_3` is as small as we like, if first `u` and then `N` is large, uniformly in `k` and in the pair; the same choice gives `e_2 <= m/2` and `e_3 <= 1`. From (5) `q + q' - 2 >= 2 sqrt(1-e_3) - 2 >= -2e_3`. As the rows of `P` have sum 1, the pairs in `ω` cost together at most `k e_3`. Hence

    E_2  >=  sum_ω f(ω)² sum_{x in ω} ψ_x(ω)² λ  -  k |f|² ( 2ν/c_R + e_3 ).

**Step 6: sum.** Since `λ <= λ_2` and `φ² + ψ² = 1`,

    <f,Lf>  >=  k |f|² ( (1-ε)λ_2 - λ_2 kV/N - 2ν/c_R - e_3 - π²/(8(R-1)²) ).

Here `1 - ε = 2(1-κ)/(2-κ) - η_1`, and `η_1 <= η/2`. Choose first `R`, then `u`, then `N_0`, so that the last four terms are together at most `γη/2`. ∎

*For transitive networks* step 5 is shorter: there `a = b >= m`, so (6) is not negative and `e_3` is not needed.

## Upper bound, from every start

Let `T_δ = (1+δ)/2 · t_rel log N`. By exchanging colours let `a <= N/2` be the number of red cards. The squared chi-squared distance from the start `A` is a sum of parts `X_k(A,t)`, `1 <= k <= a`, one for each `S^k`. The group `S_N` acts transitively on the patterns, so `X_k(A,0) = dim S^k <= binom(N,k) <= (eN/k)^k` for every `A`. If `L >= e_k` on `S^k`, then `X_k(A,t) <= (eN/k)^k exp(-2te_k)`.

Let `c_0 > 0` be the constant in Oliveira's inequality `L >= c_0 k λ_2` on `S^k` (see `every-network-mixes-a-deck-in-log-n-relaxation-times`). The case `k = 1` shows `c_0 <= 1`. Let `c = c_0/2`.

*Layers `k > N^{1-c}`.* Here `N/k < N^{c}`, so `X_k(A,T_δ) <= ( e N^{c - c_0} )^k = ( e N^{-c_0/2} )^k`. The sum over `k` tends to 0.

*Layers `k <= N^{1-c}`.* Put `η = cδ/8`. By the proposition `X_k(A,T_δ) <= e^k N^{ek}` with

    e  =  (1-κ) - (1+δ)( 2(1-κ)/(2-κ) - η )  <=  -(1-κ)(2δ+κ)/(2-κ) + 2η  <=  -cδ + cδ/4,

since `(2δ+κ)/(2-κ) >= δ` and `1-κ >= c`. So these layers contribute at most the sum of `(e N^{-3cδ/4})^k`, which tends to 0. ∎

## Lower bound

Let `ϱN <= a <= (1-ϱ)N`. For a start `A` put `Q(A) = <f, P_{2t} f>` with `f = 1_A - a/N`. By the paragraph "One pattern" on the proof page of `most-two-colour-patterns-on-expanders-mix-abruptly`, which needs no condition on the network, the total variation distance at time `t` is at least `1 - 4/Q(A)`.

**Graphs close to Ramanujan.** Let `P` be simple random walk on connected `d`-regular graphs, `d >= 3` fixed, whose second largest adjacency eigenvalue is at most `2 sqrt(d-1) + o(1)`. By Corollary 2 of the page just named, all but a vanishing fraction of the starts have distance tending to 1 at time `(1-δ) t_1`, and `t_1 = (1+o(1)) (1/2) t_rel log N`. ∎

**Transitive networks.** Let `t = (1-δ)/2 · t_rel log N`. Let `ξ` be a Gaussian vector in the eigenspace of `λ_2` whose law is invariant under the symmetries, scaled so that each `ξ(x)` has variance 1. Then `E sum ξ(x)² = N`, and `E (sum |ξ(x)|)² >= (E sum |ξ(x)|)² = 2N²/π`. So there is a vector `ξ != 0` in the eigenspace with `(sum |ξ|)² >= (2N/π) sum ξ²`. Its sum is 0. Let `A` be the set of the `a` places with the largest values of `ξ`. The sum of `ξ` over `A` is at least `min(a/N, 1 - a/N)` times the sum of the positive values, so at least `(ϱ/2) sum |ξ|`. Hence

    Q(A)  >=  exp(-2λ_2 t) <1_A, ξ>²/<ξ,ξ>  >=  N^{-(1-δ)} (ϱ²/4)(2N/π)  =  (ϱ²/(2π)) N^{δ}  ->  infinity. ∎
