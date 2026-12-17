---
rg: 2
id: a-full-deck-on-the-hypercube-mixes-abruptly-proof
kind: route
title: "Golden-Thompson splits a product into rows and columns and bounds the return probability of the deck; hypercontractivity treats the low layers"
target: a-full-deck-on-the-hypercube-mixes-abruptly
requires: []
---

**Notation.** `τ_ij` is the transposition of the places `i, j`. For symmetric weights `w` put `L_w = sum_{i<j} w(i,j)(1 - τ_ij)`; `L_G` has weight 1 on each edge of `G`. `Δ` is the Laplacian of `G` (one card), the sum of the Laplacians `Δ_i` of the factors, and `H_t = exp(-tΔ)`. `S^λ` is the irreducible representation of `S_N` for the partition `λ`, `d_λ` its dimension, `k = N - λ_1`. Constants `C, α_0, q` below depend only on `ℓ`. Put

    Z_G(T) = N! · (probability that the deck is in its first order at time 2T)
           = sum over λ of d_λ Tr_λ exp(-2T L_G).

The term `λ = (N)` is 1, and `Z_G(T) - 1` is the squared chi-squared distance from uniform at time `T`. For the upper bound we must show `Z_G((1+δ)t*) -> 1`.

**Facts used.**

1. (Hermon, Kozma, Salez, Proposition 3) `L_{H_t} <= t L_G` in every representation.
2. (Hermon, Salez 2021, Theorem 2) There is `C >= 1` with `(1/N) sum_{i<j} (1 - τ_ij) <= C L_G` for all `n` and all `G_i`. On `S^λ` the left side is the number `(N(N-1)/2 - content(λ))/N`, and `content(λ) <= N(λ_1 - 1)/2`; so it is at least `k/2`. Hence `L_G >= k/(2C)` on `S^λ`.
3. `sum_{λ_1 = N-k} d_λ² <= N^{2k}/k!`. With fact 2, `Z_G(T) <= exp(N² exp(-T/C))`; so `Z_G(T) <= e` as soon as `T >= 2C log N`.
4. (Golden, Thompson) `Tr exp(A+B) <= Tr exp(A) exp(B)` for Hermitian `A, B`.
5. (Gross) Let `α` be the logarithmic Sobolev constant: `α Ent(f²) <= <f, Δf>` for the uniform law. Then `|H_s f|_2 <= |f|_p` with `p = 1 + exp(-4αs)`. The constant of a product is the smallest one of its factors, and there are only finitely many graphs on `ℓ` places; so `α >= α_0 > 0`.

## Step 1. The return probability: `log Z_G(t*) <= 4qN`

Divide the `n` factors into two groups. Let `G'` and `G''` be the products over the groups, with `M'` and `M''` places, `M'M'' = N`. Then `-2T L_G = A + B`, where `A` contains the edges in the directions of the first group and `B` the others. In the regular representation `exp(A)` is multiplication by a probability `a` on the group of those permutations that keep each of the `N/M'` copies of `G'`; `exp(B)` is multiplication by a probability `b` on the analogous group for the `N/M''` copies of `G''`. The trace of multiplication by `x` is `N! x(id)`. A copy of `G'` and a copy of `G''` meet in one place, so a permutation in both groups is the identity, and `(ab)(id) = a(id) b(id)`. By fact 4

    Z_G(T)  <=  N! a(id) b(id).

Different copies are independent, so `a(id) = (Z_{G'}(T)/M'!)^{N/M'}`, and in the same way for `b`. From `log M! >= M log M - M` and `log N! <= N log N - N + log(eN)`,

    log( N! / ( M'!^{N/M'} M''!^{N/M''} ) )  <=  N + log(eN)  <=  3N.

With `ζ_G(T) = N^{-1} log Z_G(T)` this reads `ζ_G(T) <= 3 + ζ_{G'}(T) + ζ_{G''}(T)`. Split again, until there are `q` groups of at most `⌈n/q⌉` factors:

    ζ_G(t*)  <=  3(q-1) + (sum of the q values ζ(t*) of the groups).

By fact 3 the value of a group with `m` factors is at most 1 if `t* >= 2C m log ℓ`, that is, if `m <= n/(4gC)`. Since `g <= ℓ`, this holds for a fixed `q` that depends only on `ℓ`, once `n` is large. So `ζ_G(t*) <= 4q`.

## Step 2. Low layers, `1 <= k <= κN`

Let `u = min(δ/4, 1/8)`, `t = u/g`, `Q = H_t`. An eigenvalue of `Q` other than 1 belongs to a set of `j >= 1` factors and a nonzero eigenvalue of `Δ_i` for each of them; it is at most `e^{-uj}`. There are at most `(nℓ)^j` of them for given `j`, and at most `N` altogether.

*Weight inside a set.* For a set `B` of `k` places `sum_{i,j in B} Q(i,j) <= k (k/N)^θ` with `θ = tanh(α_0 u/g)`, where `g <= ℓ`. Indeed the left side is `N |H_{t/2} 1_B|_2² <= N |1_B|_p² = N (k/N)^{2/p}` with `p = 1 + exp(-2αt)`, and `2/p - 1 = tanh(αt) >= θ`.

*Comparison with independent cards.* Let `V` be the space of functions of `k` different places whose sum over each single place is zero. It contains each `S^λ` with `λ_1 = N - k` at least `f_λ` times, where `f_λ` counts the standard tableaux of `λ` without its first row; and `d_λ <= binom(N,k) f_λ`. Extended by zero, `V` lies in the `k`-th tensor power of the mean-zero functions on the places. There let `L_ind` be the generator of `k` independent walks with kernel `Q`. For `f` in `V` the energies differ only for pairs of occupied places: the independent walks pay `f(x)² sum_{a != b} Q(x_a,x_b)` for them, the exchange pays at least 0. So for `k <= κN`

    <f, L_Q f>  >=  <f, L_ind f> - k κ^θ |f|².

Traces of exponentials are monotone, and `Tr exp(-ΠLΠ) <= Tr exp(-L)` for the compression to a subspace (Berezin). Let `T = (1+δ) t*` and `2s = 2T/t = (1+δ)(log N)/u`. With fact 1

    sum_{λ_1 = N-k} d_λ Tr_λ exp(-2T L_G)  <=  binom(N,k) Tr_V exp(-2s L_Q)
        <=  (1/k!) ( N · exp(2s κ^θ) · Σ )^k,      Σ = sum over the eigenvalues y != 1 of Q of N^{-(1+δ)(1-y)/u}.

For `j = 1` the exponent `(1+δ)(1-y)/u` is at least `(1+δ)(1-δ/8) >= 1 + 3δ/4`. For `j = 2, 3` it is at least `7/4`. For `j >= 4` it is at least 3. So `Σ <= 4 (nℓ)³ N^{-1-3δ/4}`. Choose `κ` with `κ^θ <= uδ/8`; it depends only on `δ` and `ℓ`. Then `exp(2s κ^θ) <= N^{δ/4}`. Hence the layer `k` contributes at most `(4 (nℓ)³ N^{-δ/2})^k/k!`, and the sum over `1 <= k <= κN` tends to 0.

## Step 3. High layers, `k > κN`

By fact 2 `L_G >= κN/(2C)` on these layers. Hence at time `(1+δ)t*` they contribute at most

    exp(-δ t* κN/C) Z_G(t*)  <=  exp( 4qN - δκ (log ℓ) n N/(2gC) )  ->  0,

because everything except `n` and `N` is fixed. This proves the upper bound. ∎

## Step 4. The lower bound

Let `G_i` be a factor with gap `g`, and `h` an eigenfunction of `Δ_i` for `g` with `max |h| = 1`. Its mean is 0, so the sum of its positive values is at least `1/2`. Colour red the cards that start at places `x` with `h(x_i) > 0`, and let `F` be the sum of `h(x_i)` over the places of the red cards. At the start `F >= N/(2ℓ)`; at time `(1-δ)t*` its mean is at least `exp(-g(1-δ)t*) N/(2ℓ) = N^{(1+δ)/2}/(2ℓ)`. Its variance is at most `N`: the conditional mean given the past is a martingale; at an exchange of a red and another card its jump is the jump that belongs to the red card alone, and at an exchange of two red cards it is 0; so the variance is at most the sum of the variances of the single red cards. In equilibrium the mean is 0 and the variance is at most `N`. By Chebyshev's inequality the total variation distance tends to 1. ∎

## Remark: tori of every side

For tori `(Z/ℓ)^n` where `ℓ` grows too, the same steps should work if fact 2 holds in the form `(1/N) sum (1 - τ_ij) <= C t_rel L_G` with one constant for all of them. Haoran Zhu proved this for all networks ([Random walks versus the interchange process](https://haoran-horace-zhu.github.io/assets/pdf/zhu-random-walks-versus-interchange-process.pdf), November 2026, Theorem 1.1); see also `every-network-mixes-a-deck-in-log-n-relaxation-times`. The case of growing `ℓ` is in `decks-mix-abruptly-when-one-card-spreads-early`.
