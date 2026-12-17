---
rg: 2
id: most-two-colour-patterns-on-expanders-mix-abruptly-proof
kind: route
title: "Averaged over the starts, the squared chi-squared distance is a trace; Liggett's inequality bounds each layer of it by a constant per card, and Oliveira's inequality removes the constant"
target: most-two-colour-patterns-on-expanders-mix-abruptly
requires: [every-network-mixes-a-deck-in-log-n-relaxation-times]
---

**Notation.** `L = sum_{i<j} P(i,j)(1 - τ_ij)`, `P_t = exp(t(P-1))`, `p_t(i,j) = P_t(i,j)`, and `p_t(i,B)` is the sum of `p_t(i,j)` over `j` in `B`. A pattern is the set `A` of the places of the red cards, `|A| = a`. Exchanging the colours, we may assume `a <= N/2`. The matrix `P_{2t}` is symmetric, its rows and columns have sum 1, its eigenvalues lie between 0 and 1, and its trace is `1 + M(t)`.

**Facts used.**

* *Liggett's inequality.* For `k` red cards started from `B`, the probability that all of them are in `A` at time `t` is at most the product of `p_t(i,A)` over `i` in `B`.
* *Negative correlation.* From a fixed start, the events that the card at `i` is red and that the card at `j` is red are not positively correlated, for `i != j`. This is the case of two cards of the previous fact, by duality.
* *Oliveira's inequality.* There is a universal `c > 0` such that `L >= ck/t_rel` on the irreducible representation `S^k` of `S_N` with the shape `(N-k, k)`, for every connected network with symmetric rates. This is Theorem 1.2 of H. Zhu, [Random walks versus the interchange process](https://haoran-horace-zhu.github.io/assets/pdf/zhu-random-walks-versus-interchange-process.pdf), November 2026. The theorem on `every-network-mixes-a-deck-in-log-n-relaxation-times` gives it with `c = 1/2200`.
* On the complete graph with rates `1/N` the gap of the deck is 1 (Diaconis and Shahshahani, 1981).

## Upper half

The functions of the pattern split into `S^0, S^1, ..., S^a`, each once, and `L` respects this. Let `Y_k(t)` be the trace of `exp(-2tL)` on `S^k`; it does not depend on `a`. The squared chi-squared distance from uniform at time `t`, started from `A`, is `binom(N,a) P(A -> A in time 2t) - 1`. Its average over all `A` is

    D(t)  =  Y_1(t) + ... + Y_a(t).

**A constant per card.** For `1 <= k <= N/2` the functions of patterns with `k` red cards contain `S^k`, and all traces are nonnegative. With Liggett's inequality

    Y_k(t)  <=  sum_{|B|=k} P(B -> B in time 2t)  <=  sum_{|B|=k} prod_{i in B} p_{2t}(i,B).

Number the places of `B` in all `k!` ways and multiply out. The right side is

    (1/k!) · sum over distinct i_1, ..., i_k and over all maps s of {1,...,k} to itself of  prod_b p_{2t}(i_b, i_{s(b)}).

All terms are nonnegative, so we may drop the word "distinct". Fix `s`. If some `b` is not a value of `s`, then `i_b` occurs in one factor only, and the sum over `i_b` is 1. Remove `b` and repeat, until `s` permutes the numbers that are left. Each cycle of length `l` then gives the trace of the `l`-th power of `P_{2t}`, which is at most `1 + M(t)`. There are `k^k` maps, each with at most `k` cycles. So

    Y_k(t)  <=  (k^k/k!) (1 + M(t))^k  <=  ( e (1 + M(t)) )^k.                          (1)

At `t_1` this is `(2e)^k`.

**Removing it.** By Oliveira's inequality

    Y_k((1+δ) t_1)  <=  exp(-2 δ t_1 ck/t_rel) Y_k(t_1)  <=  x^k,      x = 2e exp(-2cδ t_1/t_rel).

Since `t_1/t_rel -> infinity`, `x -> 0`, and `D((1+δ) t_1) <= x/(1-x) -> 0`, uniformly in `a`. By Markov's inequality the squared chi-squared distance is at most `sqrt(D)` for all patterns outside a fraction `sqrt(D)`. ∎

## Lower half

Let `t = (1-δ) t_1` and `M = M(t)`. Since every `λ_m >= λ_2`, `M >= exp(2δ t_1/t_rel) M(t_1) -> infinity`.

**One pattern.** Let `f = 1_A - a/N`, `h = P_t f`, and `Q(A) = <h,h> = <f, P_{2t} f>` with the plain sum over places. For a pattern `B` let `F(B)` be the sum of `h` over `B`. The sum of `h` over all places is 0.

* If `B` is uniform, `F(B)` has mean 0 and variance `a(N-a)/(N(N-1)) · Q(A) <= Q(A)/2`.
* If `B` is the pattern at time `t` started from `A`, the mean is `<h, P_t 1_A> = <h,h> = Q(A)`. Split `h` into its positive and its negative part. By negative correlation the variance is at most `2 · (1/4) · sum h² = Q(A)/2`.

By Chebyshev's inequality with the threshold `Q(A)/2` the total variation distance is at least `1 - 4/Q(A)`.

**Most patterns have large `Q`.** Let `A` be uniform among the sets of size `a`. For a unit vector `φ` orthogonal to the constants, `<1_A, φ>²` has mean `a(N-a)/(N(N-1))`. So

    E Q  =  a(N-a)/(N(N-1)) · M  >=  ϱ(1-ϱ) M.

For the variance use the gap of the complete graph. Only exchanges of a place `x` in `A` with a place `y` outside `A` change `Q`, so

    Var Q  <=  (1/2) E  sum_{x in A, y not in A} (1/N) (Q(A^{xy}) - Q(A))².

With `g = P_{2t} f` and `p(x) = p_{2t}(x,x)`,

    Q(A^{xy}) - Q(A)  =  2(g(y) - g(x)) + z,      0 <= z = p(x) + p(y) - 2 p_{2t}(x,y) <= p(x) + p(y).

The square is at most `8 (g(x)-g(y))² + 4 p(x)² + 4 p(y)²`.

* As `g` has sum 0, the sum of `(g(x)-g(y))²` over all unordered pairs is `N <g,g>`, and `<g,g> = <f, P_{4t} f> <= Q(A)`.
* The sum of `4 p(x)² + 4 p(y)²` over `x` in `A` and `y` outside `A` is at most `4N` times the sum of `p(x)²` over all places. Since `p(x) <= 1`, this is at most `4N (1+M)`.

So

    Var Q  <=  4 E Q + 2(1+M),

and `Var Q / (E Q)² <= 4/(ϱ(1-ϱ)M) + 2(1+M)/(ϱ²(1-ϱ)² M²) -> 0`. By Chebyshev's inequality `Q(A) >= ϱ(1-ϱ)M/2` for all but a vanishing fraction of the patterns, and this tends to infinity. ∎

## Corollaries

**Corollary 1.** The sum of `λ_2, ..., λ_N` is the trace of `1 - P`, at most `N`. So their mean is at most `N/(N-1)`. By Jensen's inequality `M(t) >= (N-1) exp(-2tN/(N-1))`. So `t_1 >= (N-1) log(N-1)/(2N)`, which is much larger than `t_rel` if `t_rel = o(log N)`. ∎

**Corollary 2.** Always `M(t) <= N exp(-2λ_2 t)`, so `t_1 <= (1/2) t_rel log N`. For the other direction use a theorem of Serre: for each `ε > 0` there is `c(ε,d) > 0` such that every `d`-regular graph has at least `c(ε,d) N` adjacency eigenvalues above `2 sqrt(d-1) - ε`.

*Proof of Serre's theorem.* Let `G` be the adjacency matrix and `θ = 2 sqrt(d-1)`. Different closed walks on the `d`-regular tree project to different closed walks on the graph. So each diagonal entry of `(G+d)^m` is at least the same entry for the tree, and the `m`-th root of that one tends to `d + θ`. Fix `m` so large that it is at least `(d + θ - ε/2)^m`. All eigenvalues of `G + d` lie in `[0, 2d]`. If `n` of them are above `d + θ - ε`, the trace gives `N (d + θ - ε/2)^m <= n (2d)^m + N (d + θ - ε)^m`, so `n >= c(ε,d) N`.

One of these eigenvalues may belong to the constants. By assumption `λ_2 >= 1 - 2 sqrt(d-1)/d - o(1)`. So `M(t) >= (c(ε,d) N - 1) exp(-2(λ_2 + 2ε/d) t)` for large `N`, and `t_1 >= (1 - o(1)) log N/(2(λ_2 + 2ε/d))`. Let `ε -> 0`. The same theorem gives `λ_2 <= 1 - 2 sqrt(d-1)/d + o(1)`, hence the value of `t_rel`. For random `d`-regular graphs the assumption holds with probability tending to 1, by Friedman's theorem. ∎

**Corollary 3.** The eigenvalues of `1 - P` are `2j/d` with multiplicity `binom(d,j)`, so `1 + M(t) = (1 + exp(-4t/d))^d`. At `t_1` this is 2, so `exp(-4t_1/d) = 2^{1/d} - 1`, which is about `(log 2)/d`. Hence `t_1 = (1+o(1)) (d log d)/4`, and `t_1/t_rel` is about `(log d)/2`. ∎

## Where the average is needed

For a single pattern `A` with `a` red cards the part of the squared distance in `S^k` is

    X_k(A,t) = binom(N,a)/binom(N-2k,a-k) · <1_{[A]^k}, Π_k exp(-2tL) 1_{[A]^k}>,

where `[A]^k` is the family of all `k`-subsets of `A` and `Π_k` the projection on `S^k` inside the functions of `k`-subsets. On a transitive network every entry of `P_{2t}` at time `t_1` is at most `2/N`. Dropping `Π_k` and using Liggett's inequality then gives at most `(Ca/k)^k` at time `t_1`. For `a` of order `N` and small `k` this is too much, because the constants, which should have been projected away, are counted. For `k = 1` the projection can be kept, on every network: `X_1(A,t) <= N exp(-2λ_2 t)`, which is small after `(1/2) t_rel log N`. For the graphs of Corollary 2 this is `(1+o(1)) t_1`, so there one card alone allows the same time for every pattern.
