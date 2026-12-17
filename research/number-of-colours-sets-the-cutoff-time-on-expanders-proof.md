---
rg: 2
id: number-of-colours-sets-the-cutoff-time-on-expanders-proof
kind: route
title: "The energy bound for few cards holds for every shape; counting q^k colourings of k cards then gives the upper bound, and one statistic that adds up all colours gives the lower bound"
target: number-of-colours-sets-the-cutoff-time-on-expanders
requires: [exclusion-on-expanders-has-cutoff, most-two-colour-patterns-on-expanders-mix-abruptly, every-network-mixes-a-deck-in-log-n-relaxation-times]
---

**Notation** as on the proof page of `exclusion-on-expanders-has-cutoff`: `P`, `N`, `p_0`, `γ`, `λ_2`, `L`, `p_s = exp(s(P-1))`. The nonzero eigenvalues of `1 - P` are `λ_2 <= ... <= λ_N`, and `M(t) = exp(-2λ_2 t) + ... + exp(-2λ_N t)`. For a shape `λ` with `N` boxes let `k` be the number of boxes below the first row, `λ'` the shape formed by them, `S^λ` the irreducible representation and `f^λ` its dimension.

## 1. The energy bound for every shape

**Proposition.** Let `0 < c, η < 1`. There is `N_0`, depending on `c, η, p_0, γ` only, such that for `N >= N_0` and `1 <= k <= N^{1-c}`, with `κ = (log k)/(log N)`,

    L  >=  k λ_2 ( 2(1-κ)/(2-κ) - η )      on every S^λ with k boxes below the first row.

*Proof.* Let `V` be the space of functions `f(x_1, ..., x_k)` of `k` different places. It contains every such `S^λ`. For each `i` consider the map that sums `f` over all places that `x_i` can take while the other `k-1` cards stay. It commutes with `S_N` and goes to the functions of `k-1` different places. These contain only shapes with at most `k-1` boxes below the first row. So the map vanishes on every copy of `S^λ`:

    sum over y, not a place of the other cards, of f(x_1, ..., y, ..., x_k)  =  0      (y at position i).

This is (1) of the page named above, for labelled cards. The energy of `f` is

    (1/2) sum_X sum_i sum_{y not in X} P(x_i, y) ( f(X) - f(X with x_i replaced by y) )²

plus the terms in which two of the `k` cards change places. These are not negative, and we drop them. Steps 1 to 6 there treat one moving card at a time, with the set `B` of the places of the others, and use nothing but (1) and this formula. Here `B` is the set of the places of the other `k-1` cards, for a fixed position `i`. In step 5 the pair `x, y` is now a pair of two labelled cards on neighbouring places; both terms of the pair belong to the same `X` and carry the same factor `f(X)²`. So the steps hold word for word. ∎

## 2. Upper bound

Let the pattern have at most `q` colours, with any numbers of cards, and let `μ` be the shape of these numbers. The squared chi-squared distance from the start `A` is a sum of parts `X_k(A,t)`, `k >= 1`, one for the shapes with `k` boxes below the first row. As `S_N` acts transitively on the patterns, `X_k(A,0)` is the dimension of that part, the sum of `K_{λμ} f^λ`, where `K_{λμ}` is the number of semistandard tableaux of shape `λ` with content `μ`.

**Count.** `X_k(A,0) <= binom(N,k) q^k <= (e q N/k)^k`.

*Proof.* The first row of a semistandard tableau is determined by the other rows and the content. So `K_{λμ}` is at most the number `s(λ')` of semistandard tableaux of shape `λ'` with entries up to `q`. Also `f^λ <= binom(N,k) f^{λ'}`: choose the numbers below the first row, then their order. By the Robinson-Schensted-Knuth correspondence the sum of `s(λ') f^{λ'}` over all shapes `λ'` with `k` boxes is `q^k`, the number of words. ∎

Let `q <= N^{α+o(1)}` with `0 <= α <= c_0/(2-c_0)`, where `0 < c_0 < 1` is a constant with `L >= c_0 k λ_2` on every `S^λ` (Oliveira's inequality). Let `0 < δ < 1` and

    T  =  (1+δ)(1+α)/2 · t_rel log N.

Since `2α <= (1+α) c_0`, we can fix `c` with `0 < c < 1`, `α <= c` and `c + α < (1+δ)(1+α) c_0`.

*Layers `k > N^{1-c}`.* `X_k(A,T) <= ( e N^{c+α-(1+δ)(1+α)c_0+o(1)} )^k`, and the sum over `k` tends to 0.

*Layers `k <= N^{1-c}`.* By the proposition `X_k(A,T) <= e^k N^{(e+o(1))k}` with

    e  =  1-κ+α - (1+δ)(1+α)( 2(1-κ)/(2-κ) - η ).

We have

    (1+α) · 2(1-κ)/(2-κ) - (1-κ+α)  =  κ(1-κ-α)/(2-κ)  >=  0,      since κ <= 1-c <= 1-α.      (7)

So `e <= -δ · 2(1-κ)/(2-κ) + 4η <= -cδ + 4η`. With `η = cδ/8` the sum over `k` of `(e N^{-cδ/2+o(1)})^k` tends to 0. ∎

## 3. Lower bound

Let `2 <= q <= N` divide `N`, and let each colour have `n = N/q` cards. For a colouring `C` of the places let `1_a` be the indicator function of colour `a` and `f_a = 1_a - 1/q`. Fix `t > 0`.

**Proposition.** Consider a sequence of irreducible symmetric stochastic matrices with `N -> infinity`, and times `t` with `q M(t) -> infinity` and `e^{λ_2 t} M(t) -> infinity`. Then from all but a vanishing fraction of the starts the total variation distance at time `t` tends to 1.

*Proof.* Let `C` be the start and `h_a = p_t f_a`. Let `C_s` be the colouring at time `s`, and

    F  =  sum_x h_{C_t(x)}(x),      Q  =  sum_a <f_a, p_{2t} f_a>  =  sum_a |h_a|².

*In equilibrium.* The sums of `h_a(x)` over `x` and over `a` are 0. So `F` has mean 0, and by Hoeffding's formula its variance is `(n/(N-1)) Q <= 2Q/q`.

*From the start `C`: the mean.* It is the sum over `a` of `<p_t 1_a, h_a>`, so it is `Q`.

*From the start `C`: the variance.* Let `u_a^s = p_{2t-s} f_a`. The sum over `x` of `u^s_{C_s(x)}(x)` is a martingale for `0 <= s <= t` that ends in `F`. If the cards at `x` and `x'` change places, it changes by the sum of two differences, one for each card. So by `(v+w)² <= 2v² + 2w²`

    Var F  <=  2 ∫_0^t sum_{x,x'} P(x,x') sum_a sum_y p_s(x,y) 1_a(y) ( u_a^s(x') - u_a^s(x) )² ds.

Now average over the starts `C`. Fix `x, x', y` and let `r(z) = p_{2t-s}(x',z) - p_{2t-s}(x,z)`; its sum is 0. Given that `y` has colour `a`, the other places are exchangeable. The mean of the sum of `r(z) f_a(z)` is then `r(y)(1-1/q) N/(N-1)`, at most `|r(y)|` in absolute value, and its variance is at most `(2/q) sum r²`. So the average of the sum over `a` of `1_a(y) (sum_z r(z) f_a(z))²` is at most `r(y)² + (2/q) sum r²`. Since `p_s(x,y) <= 1/N + e^{-λ_2 s} <= 1/q + e^{-λ_2 s}`, and since the sum of `P(x,x') r(z)²` over `x, x', z` is the sum of `2λ_m exp(-2λ_m(2t-s))` over `m >= 2`,

    average of Var F  <=  2 ∫_0^t ( 3/q + e^{-λ_2 s} ) sum_m 2λ_m e^{-2λ_m(2t-s)} ds  <=  ( 6/q + 4 e^{-λ_2 t} ) M(t).

(The integral of `e^{-λ_2 s} e^{-2λ_m(t-s)}` over `[0,t]` is at most `e^{-λ_2 t}/(2λ_m - λ_2) <= e^{-λ_2 t}/λ_m`.)

*The size of `Q`.* Let `A = p_{2t} - 1/N`; its row sums are 0, its trace is `M(t)`. The average of `Q` over the starts is `(1-1/q)(N/(N-1)) M(t) >= M(t)/2`. For the variance we use that random transpositions with rate `1/N` for each pair have spectral gap 1. If the colours `a` and `b` of `x` and `y` are exchanged, `Q` changes by twice the sum over `z != x,y` of `(A(x,z)-A(y,z))(1_b(z)-1_a(z))`. Given the colours of `x` and `y`, the values `1_b(z) - 1_a(z)` are exchangeable, have sum 0 and mean square at most `2/q`. For exchangeable values `v(z)` on `m` places with sum 0 and mean square `s²`, the mean square of the sum of `r(z) v(z)` is at most `s² m/(m-1)` times the sum of `r(z)²`, so at most `2 s²` times this sum. So the mean square of the change is at most `(16/q) sum_z (A(x,z)-A(y,z))²`, and

    Var Q  <=  (1/2)(1/N)(16/q) · N · trace of A²  =  (8/q) M(2t)  <=  (8/q) e^{-2λ_2 t} M(t).

Divided by `M(t)²` this is at most `8/(q M(t))`, which tends to 0. So `Q >= M(t)/4` for all but a vanishing fraction of the starts.

*End.* Compare `F` with `Q/2`. By Chebyshev's inequality the total variation distance is at least `1 - 4 Var F/Q² - 8/(qQ)`. For all but a vanishing fraction of the starts the two terms are small, since `(6/q + 4e^{-λ_2 t})/M(t) -> 0`. ∎

**Graphs close to Ramanujan.** Let `P` be simple random walk on connected `d`-regular graphs, `d >= 3` fixed, whose second largest adjacency eigenvalue is at most `2 sqrt(d-1) + o(1)`. Let `q = N^{α+o(1)}` with `0 <= α <= 1`, and `t = (1-δ)(1+α)/2 · t_rel log N`. Let `M(t_1) = 1`. By Corollary 2 of `most-two-colour-patterns-on-expanders-mix-abruptly`, `t_1 = (1+o(1)) (1/2) t_rel log N`.

* *`t >= t_1`.* This happens for large `N` only if `α > 0`. Since `log M` is convex with the values `log(N-1)` at 0 and 0 at `t_1`,

      log M(t)  >=  (1 - t/t_1) log(N-1)  =  ( 1 - (1-δ)(1+α) + o(1) ) log N.

  So `q M(t) >= N^{δ(1+α)+o(1)}` and `e^{λ_2 t} M(t) >= N^{1-(1-δ)(1+α)/2+o(1)}`, and both tend to infinity.
* *`t < t_1`.* Going back from `t_1` to `t` each term of `M` grows at least by the factor `e^{2λ_2(t_1-t)}`, so `M(t) >= e^{2λ_2(t_1-t)} >= 1`. If `α > 0`, then `q -> infinity` and `λ_2 t -> infinity`, and this is enough. If `α = 0`, then `t <= (1-δ/2) t_1` for large `N`, and `M(t)` itself tends to infinity, since `λ_2 t_1` does. ∎
