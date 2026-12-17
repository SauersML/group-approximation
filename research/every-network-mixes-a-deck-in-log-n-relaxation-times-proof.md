---
rg: 2
id: every-network-mixes-a-deck-in-log-n-relaxation-times-proof
kind: route
title: "The square root of the joint state of one place with half of all places is a Hilbert-space valued function on the network; its Poincaré inequality forces near-exchangeability everywhere"
target: every-network-mixes-a-deck-in-log-n-relaxation-times
requires: []
---

The theorem is due to Haoran Zhu ([Random walks versus the interchange process](https://haoran-horace-zhu.github.io/assets/pdf/zhu-random-walks-versus-interchange-process.pdf), November 2026), whose earlier and shorter proof uses the same main idea. This proof was written without having seen it.

**Notation.** `L_w = sum_{i<j} w(i,j)(1 - τ_ij)`; `Δ` is the generator of one card with gap `γ`, and `H = exp(-tΔ)`. `S^λ` is the irreducible representation for the partition `λ`, `k = N - λ_1`. On `S^λ` the operator `sum_{i<j} τ_ij` is the number `content(λ)`, and `(1/N) sum_{i<j} (1 - τ_ij)` is a number between `k/2` and `k`. So it is enough to show `L_w >= γk/2200` on every `S^λ`.

**Facts used.**

1. (Hermon, Kozma, Salez, Proposition 3, from the octopus inequality) `L_H <= t L_w`.
2. (Lieb) For density matrices `ρ, σ` the number `Tr ρ^{1/2} σ^{1/2}` does not decrease under a partial trace.

Let `δ = 1/212` and `t = log(1/δ)/γ`. Then `H` has entries `>= 0` and row sums 1, and `H = J/N + E`, where `J` is the matrix of ones, `E >= 0` as a matrix, `|E| <= δ`, and `E` kills constants.

## Long first row: `k <= N/2`

(Alon) `S^λ` lies in the space of functions of `k` different places whose sum over each place is zero. Extended by zero they lie in the `k`-th tensor power of the mean-zero functions, where `k` independent walks with kernel `H` have energy at least `k(1-δ)|f|²`. For a pair of occupied places the independent walks pay `2 H(x_a,x_b) f(x)²`, the exchange at least 0. For a set `B` of `k` places `sum_{i,j in B} H(i,j) <= k²/N + δk`. Hence

    L_H  >=  k (1 - 2δ - k/N)  >=  k/408.

## Short first row: `k > N/2`

Realize `S^λ` inside `(C^n)^{⊗N}`, with `n` at least the number of rows of `λ`, where `τ_ij` exchanges the tensor factors `i` and `j`. Let `ψ` be a unit vector in it, and

    T_ij = <ψ, τ_ij ψ>,   U_ij = 1 - T_ij in [0,2],   <ψ, L_H ψ> = (1/2) sum_{i≠j} H(i,j) U_ij = ηN.

We show `η >= 1/408`.

Let `A` be a set of `⌊N/2⌋` places and `B` the other ones, `b = |B|`. For `i` in `B` let `ρ_i` be the reduced state of `ψ` on the factors `{i} ∪ A`, seen as a matrix on `C^n ⊗ (C^n)^{⊗A}`, and `Z_i = ρ_i^{1/2}`. In the Hilbert-Schmidt norm `|Z_i| = 1`.

**(a) Exchangeable places have the same relation to `A`.** For `i, j` in `B` the state `τ_ij ψ` has the reduced state `ρ_j` on `{i} ∪ A`. For pure states the quantity in fact 2 is the squared overlap. So `Tr Z_i Z_j >= T_ij²`, and

    |Z_i - Z_j|² = 2 - 2 Tr Z_i Z_j  <=  2(1 - T_ij)(1 + T_ij)  <=  4 U_ij.

**(b) The relation to `A` decides exchangeability with `A`.** For `a` in `A` let `Π_a` be the projection on the vectors that are antisymmetric in the first factor and the factor `a`. For `j` in `B` we have `U_ja = 2 Tr(Π_a ρ_j) = 2 |Π_a Z_j|²`. So for `i, j` in `B`

    U_ja  <=  2 U_ia + 4 |Z_i - Z_j|².

**(c) Poincaré inequality.** Since `|Z_i| = 1`, `E >= 0` and `|E| <= δ`,

    sum_{i,j in B} E(i,j) |Z_i - Z_j|²  =  2<1_B, E 1_B> - 2 sum E(i,j) <Z_i, Z_j>  >=  -2δb.

With (a), and `H = J/N + E`,

    D := (1/N) sum_{i,j in B} |Z_i - Z_j|²  <=  4 sum_{i≠j in B} H(i,j) U_ij + 2δb.

**(d) From one place to all.** Multiply (b) by `H(i,a)/b` and sum over `i, j` in `B` and `a` in `A`. On the right, `sum_a H(i,a) <= 1`. On the left, `sum_{i in B} H(i,a) = b/N + (E 1_B)(a)`; as `U <= 2` and `|E 1_B| <= δ sqrt(b)`, the second part changes the sum by at most `2δ sqrt(b|A|) <= δN`. So

    (1/N) sum_{j in B, a in A} U_ja  <=  2 sum_{i in B, a in A} H(i,a) U_ia + (4N/b) D + δN.

**(e) Average over `A`.** Let `Ū` be the mean of `U_ij` over all pairs. For `N` even, `|A| = b = N/2`; an ordered pair lies in `B x A` with probability `N/(4(N-1)) <= 1/2` and in `B x B` with probability at most `1/4`. As `sum_{i≠j} H(i,j) U_ij = 2ηN`, (c) and (d) give

    (N/4) Ū  <=  2ηN + 8(2ηN + δN) + δN,      so  Ū <= 72η + 36δ.

For `N` odd, `N >= 3`, both probabilities are `(N+1)/(4N) <= 1/3`, `b <= 2N/3`, `N/b <= 2`, `|A|b/N >= 2N/9`, and in the same way `Ū <= 102η + 53δ`. So this holds for all `N`.

**(f) End.** The mean of `T_ij` over all pairs is `2 content(λ)/(N(N-1)) <= (λ_1 - 1)/(N - 1) <= λ_1/N < 1/2`. So `Ū > 1/2`, and with `δ = 1/212` we get `102η > 1/4`, that is `η > 1/408`. As `k <= N`, this gives `L_H >= k/408`.

## Conclusion

In both cases `L_w >= L_H/t >= γk/(408 log 212) >= γk/2200`, because `408 · 5.36 < 2200`. This proves the theorem.

For the corollary, the squared chi-squared distance at time `T` is `sum_{λ≠(N)} d_λ Tr_λ exp(-2T L_w)`, where `d_λ` is the dimension. Since `sum_{λ_1 = N-k} d_λ² <= N^{2k}/k!`, it is at most `sum_{k>=1} (N² exp(-γT/1100))^k/k!`. ∎
