---
rg: 2
id: decks-mix-abruptly-when-one-card-spreads-early-proof
kind: route
title: "Count rows relative to the layer: long rows cost only N^{o(k)} in dimension, short rows cost the full energy, and Oliveira's inequality covers the rest"
target: decks-mix-abruptly-when-one-card-spreads-early
requires: [whole-decks-on-roomy-networks-mix-abruptly, every-network-mixes-a-deck-in-log-n-relaxation-times, a-full-deck-on-the-hypercube-mixes-abruptly, coloured-cards-on-the-hypercube-mix-abruptly]
---

**Notation and facts used.** `L_Q`, `S^λ`, `d_λ`, `Tr_λ`, `γ_λ(Q)` and Lemmas 1 to 5 are those of the proof page of `whole-decks-on-roomy-networks-mix-abruptly`. Throughout `k = N - λ_1`, `0 < δ < 1` is fixed, and `T = (1+δ)/2 · t_rel log N`. The squared chi-squared distance of the deck at time `T` is

    χ²(T) = sum_{λ != (N)} d_λ Tr_λ exp(-2T L_P).

*Oliveira's inequality* (H. Zhu, [Random walks versus the interchange process](https://haoran-horace-zhu.github.io/assets/pdf/zhu-random-walks-versus-interchange-process.pdf), November 2026, Theorems 1.1 and 1.2; see also `every-network-mixes-a-deck-in-log-n-relaxation-times`): there is a universal `c > 0` with `γ_λ(P) >= ck/t_rel` for all `λ`.

## Theorem A, upper bound

Write `M_u = N max_i P_{u t_rel}(i,i)`; this is `N^{o(1)}` for each fixed `u`, and `trace P_{u t_rel} <= M_u`.

**Low layers.** Let `u = min(δ/(1+δ), 1/8)` and `κ = uδ/(4(1+δ)M_u)`. Section 2 of the proof page cited above uses only that `M_u` is a number: by its Lemma 2 the layers `1 <= k <= κN` contribute at most `exp((2M_u + 1) N^{-δ/4}) - 1`. This tends to 0, since `M_u = N^{o(1)}`.

**High layers.** Now `k > κN`, so `N/k <= N^{o(1)}`, uniformly in these `k`. Put `η' = c/2`, `η = η'/8`, `v = 1/8`, `M = M_v`. For a given `λ` let `R >= 1` be the smallest number such that all rows below row `R` have at most `q_0 = ηk/M` boxes, and let `m` be the number of boxes below row `R`. The rows `2, ..., R` have more than `q_0` boxes each and at most `k` together, so `R <= 1 + M/η = N^{o(1)}`.

*Dimension.* `d_λ <= binom(N,k) f_λ`, where `f_λ` counts the standard tableaux of `λ` without its first row, and `f_λ <= R^k sqrt(m!)` (choose which of the `k` numbers lie in each of the rows `2, ..., R` and which lie below). With `binom(N,k) <= (eN/k)^k`

    d_λ²  <=  (eN/k)^{2k} R^{2k} m^m  <=  N^{o(k)} N^m.

There are at most `exp(C sqrt N) = N^{o(k)}` partitions. So it is enough to show `d_λ² exp(-2T γ_λ(P)) <= N^{o(k) - η'k}`.

*Case `m >= η'k`.* By Lemmas 1 and 3, with `Q = P_{v t_rel}`,

    γ_λ(P)  >=  (1/(v t_rel)) ( m/2 - (1/2 + q_0) M )  =  (8/t_rel) ( m/2 - M/2 - ηk ).

Here `ηk <= m/8`, and `M/2 <= m/8` for large `N`, because `M = N^{o(1)}` and `m >= η'k >= N^{1-o(1)}`. So `γ_λ(P) >= 2m/t_rel` and `2T γ_λ(P) >= 2m log N`. The term is at most `N^{o(k)} N^{m-2m} <= N^{o(k)-η'k}`.

*Case `m < η'k`.* Oliveira's inequality gives `2T γ_λ(P) >= ck log N = 2η'k log N`. The term is at most `N^{o(k)} N^{η'k - 2η'k}`.

So `χ²(T) -> 0`. ∎

## Theorem A, lower bound

At `t = (1-δ)/2 · t_rel log N` Section 5 of the proof page cited above gives total variation distance at least `1 - (8(1+h_max) + 8)/S(t)` with `h_max <= M_1 = N^{o(1)}` and `S(t) >= N^δ`. This tends to 1. ∎

## Theorem B

**Small sets.** Let `M(θ)` be the number of nonzero eigenvalues of `1 - P` below `θ`. For a set `B` of `k` places and `t >= 0`

    sum_{i,j in B} P_t(i,j)  <=  k ( k/N + e^{-θt} + k M(θ)/N ).

*Proof* (found by another AI agent). Let `E` be the projection on the eigenspaces with nonzero eigenvalues below `θ`. It commutes with the symmetries, so `E(x,x) = M(θ)/N` for all `x`, and `|E 1_B| <= sum_{x in B} |E δ_x| = k (M(θ)/N)^{1/2}`. The constants give `k²/N`, the range of `E` at most `|E 1_B|² <= k² M(θ)/N`, and the other eigenvalues at most `e^{-θt} k`. ∎

**Upper bound.** Let `r` be the number of colours. As on the proof page of `coloured-cards-on-the-hypercube-mix-abruptly`, the squared chi-squared distance from every start is at most `sum K_{λc} d_λ exp(-2T γ_λ(P))` over the shapes with at most `r` rows; for given `k` the sum of `K_{λc} d_λ` is at most `binom(N,k) C_r^k`. If `y < 1` bounds the eigenvalues of `P_t` other than the largest one, then `γ_λ(P) >= (k(1-y) - c_k)/t`, where `c_k` is the largest value of the sum over `i != j` in the bound above.

*Layers `k <= N^{1-ε}`,* with `ε > 0` fixed below. Take `t = u t_rel` with `u = δ/4`, and `θ = Aλ_2` with `e^{-Au} <= uδ/16`. Since `M(θ) = N^{o(1)}`, `c_k <= k uδ/8` for large `N`. So `γ_λ(P) >= (k/t_rel)(1 - δ/8 - δ/8)`, and `2T γ_λ(P) >= (1+δ)(1-δ/4) k log N >= (1+δ/2) k log N`. With `binom(N,k) <= N^k/k!` these layers contribute at most `sum_k (C_r N^{-δ/2})^k/k! -> 0`.

*Layers `k > N^{1-ε}`.* As the shapes have at most `r` rows, `k <= (1-1/r)N`. With `t = t_rel log(4r)` the gap alone gives `γ_λ(P) >= k/(2r log(4r) t_rel)`, so `exp(-2T γ_λ(P)) <= N^{-4εk}` for `ε = 1/(8r log(4r))`. And `binom(N,k) C_r^k <= (e C_r N/k)^k <= (e C_r)^k N^{εk}`. The sum tends to 0. ∎

**Lower bound.** Let `M_2` be the multiplicity of `λ_2`; it is `N^{o(1)}`. Let `φ` be an eigenfunction for `λ_2` with `sum φ² = N`. By transitivity `φ(x)² <= N · M_2/N = M_2`. So `sum |φ| >= N/sqrt(M_2)`, and the sum of the positive values is at least half of that. Put the `k` cards of the given colour on the places with the largest values of `φ`; the sum of `φ` over these places is at least `ϱN/(2 sqrt(M_2)) = N^{1-o(1)}`. Let `F(t)` be the sum of `φ` over the places of these cards at time `t`. At `t = (1-δ)/2 · t_rel log N` its mean is `N^{(1+δ)/2 - o(1)}`. By Lemma 5 its variance is at most `2 sum_x E_x φ(X_t)² = 2N`, over all starting places `x`, and the same holds in equilibrium, where the mean is 0. By Chebyshev's inequality the total variation distance tends to 1. ∎

## Tori

Every sequence of pairs `(n,d)` with `n^d -> infinity` has a subsequence in which `n` is constant or tends to infinity.

*`n -> infinity`.* By Section 6 of the proof page cited above, `N max_i P_{u t_rel}(i,i) <= C_u^d` with `C_u` not depending on `n` and `d`. As `N = n^d`, this is `N^{(log C_u)/log n} = N^{o(1)}`. So (R°) holds and Theorem A applies. For grids the same is true.

*`n` constant.* Then `d -> infinity`, and the torus is a product of `d` equal connected graphs of fixed size: `a-full-deck-on-the-hypercube-mixes-abruptly`.

For the condition of Theorem B: an eigenvalue of `1 - P` below `Aλ_2` belongs to a character that is nontrivial in at most `A` coordinates, and in each of them there are at most `C sqrt(A)` choices. So there are at most `(C_A d)^A` of them. This is `N^{o(1)}`, because `N >= 2^d` and `N -> infinity`. ∎
