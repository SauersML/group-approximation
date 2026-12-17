---
rg: 2
id: k-cards-cost-a-twentieth-of-k-free-cards-everywhere-proof
kind: route
title: "Wait until the walk of one card is almost spread out; then compare with the complete graph through the square roots of the states of one place and a random half of the others"
target: k-cards-cost-a-twentieth-of-k-free-cards-on-every-network
requires: []
---

**Setting.** `Q` is a symmetric matrix on `N` places with entries `>= 0` and row sums 1. All its eigenvalues except one eigenvalue 1 lie in `[0,c]`, `0 < c < 1`. `J` has all entries `1/N`, and `E = Q - J`; so `0 <= E <= c` as an operator, and `|E(x,y)| <= Q(x,y) + 1/N`. For a symmetric matrix `M` let `H_M = sum_{x != y} M(x,y) τ_xy` (ordered pairs). Then

    L_Q = sum_{x<y} Q(x,y)(1-τ_xy) = (N - tr Q - H_Q)/2.

`|w|_2` is the Hilbert-Schmidt norm. For a shape `λ` let `k = N - λ_1`. On it `H_J` is `2/N` times the sum of the contents, so `H_J <= λ_1 - 1`.

## 1. When one card is almost spread out

**Proposition.** For every `K > 0` and every shape

    L_Q  >=  ( k - b N )/2,      b = 4K/27 + sqrt(2c) ( sqrt(1 + 1/K) + sqrt(1/K) ) + 1.62 c.          (1)

*Proof.* Every irreducible representation occurs in `(C^q)^{⊗N}` with `q = N`, where `τ_xy` exchanges two factors. Let `ψ` be a unit vector there, of type `λ`. We bound `<ψ,H_E ψ>` from above, without any trace of `q`.

*A random half.* Let `A` contain each place with probability 1/2, independently, and `n = N - |A|`. For `x` not in `A` let `ρ_x` be the state of `ψ` on `x` and `A`, read as an operator on `C^q ⊗ H_A`, the same space for all `x`. Let `v_x = sqrt(ρ_x)`, so `|v_x|_2 = 1`. For `z` in `A` let `T_z` exchange the factor `C^q` with the factor `z`. Put

    S_x = 2 sum_{z in A} E(x,z) T_z,    h(t) = min(1, sqrt(max(t,0)/K)),    h_x = h(S_x),    w = (1/N) sum_{y not in A} v_y.

For `x` not in `A` let `S'_x` be the sum of `E(x,y) τ_xy` over `y != x` not in `A`. A pair lies outside `A` with probability 1/4, so

    <ψ,H_E ψ> = 4 𝔼 sum_{x not in A} ( <(1-h_x)ψ, S'_x ψ> + <h_x ψ, S'_x ψ> ).

*First part.* On `ψ` the operator `S_x` is `2 sum_{z in A} E(x,z) τ_xz`. So `(2S'_x - S_x)ψ = 2 sum_{y != x} ±E(x,y) τ_xy ψ` with independent fair signs, and the mean square of its norm is at most `4e_x²`, `e_x² = sum_{y != x} E(x,y)²`. And `<(1-h_x)ψ, S_x ψ> <= max t(1-h(t)) = 4K/27`, attained at `t = 4K/9`. So for given `x` outside `A` the mean of the first term is at most `2K/27 + e_x`. Together the first part is at most `(4K/27) N + 2 sum_x e_x`. With `τ = tr E/N`, which lies in `[0,c]`,

    sum_x e_x²  =  tr E² - sum_x E(x,x)²  <=  N(cτ - τ²),      so    2 sum_x e_x  <=  2N sqrt(cτ - τ²).

*Second part.* Read `ψ` as an operator from the space of the places other than `x` and `A` to `C^q ⊗ H_A`. It is `v_x U` with a partial isometry `U`. The vector `τ_xy ψ` has on `x` and `A` the state that `ψ` has on `y` and `A`, so it is `v_y U'`. By Hölder's inequality with the exponents 4, 2, 4

    |<h_x ψ, τ_xy ψ>|  <=  |v_x^{1/2} · v_x^{1/2} h_x v_y^{1/2} · v_y^{1/2}|_1  <=  <u_x,v_y>^{1/2},      u_x = h_x v_x h_x,  |u_x|_2 <= 1.

Here `<u_x,v_y> >= 0`. We need the sum of `<u_x,w>`. Since `|h²w - wh²|_2² >= 0`, `tr(h²wh²w) <= tr(h⁴w²)`, so `|h_x w h_x|_2 <= |h_x² w|_2`, and `h(t)² <= |t|/K` gives `|h_x² w|_2 <= |S_x w|_2/K`. For the fixed operator `w` the bound `|E| <= c`, applied to the field `z -> T_z w` on `A`, gives `sum_{x not in A} |S_x w|_2² <= 4c²|A||w|_2²`, and `|w|_2 <= n/N`. Hence

    sum_{x not in A} <u_x,w>  =  sum_x tr(v_x h_x w h_x)  <=  (1/K) sqrt(n) · 2c sqrt(|A|) · n/N  <=  cn/K,      in the mean at most cN/(2K).

Now `|E(x,y)| <= Q(x,y) + 1/N`. *With `Q`:* by the Cauchy-Schwarz inequality the mean of `sum_{x != y} Q(x,y) <u_x,v_y>^{1/2}` over pairs outside `A` is at most the square root of the product of two means. The mean of the sum of `Q` is at most `N/4`. In the other, terms `x = y` may be added, `Q = J + E`, `J` gives `sum_x <u_x,w>` and `E` at most `cn`; together at most `(cN/2)(1 + 1/K)`. *With `1/N`:* in the same way at most `( N/4 · cN/(2K) )^{1/2}`, since the mean of `n(n-1)/N` is at most `N/4`. After multiplication by 4 the second part is at most

    N sqrt(2c) ( sqrt(1+1/K) + sqrt(1/K) ).

*Sum.* `tr Q = 1 + τN` and `H_Q = H_J + H_E`. So

    2 L_Q  >=  N - 1 - τN - (λ_1 - 1) - N ( 4K/27 + 2 sqrt(cτ-τ²) + sqrt(2c)(sqrt(1+1/K) + sqrt(1/K)) ).

The largest value of `τ + 2 sqrt(cτ - τ²)` is `c(1+sqrt 5)/2 <= 1.62c`. ∎

## 2. Fewer cards (H. Zhu, G. Alon)

For the same `Q`, on every shape with `k` boxes below the first row,

    L_Q  >=  k ( 1 - 2c - (1-c) k/N ).                                                                  (2)

This is the bound after Lemma 5.4 in arXiv:2610.22151. With the first range of section 3 it is Theorem 1.3 of H. Zhu, *The interchange process versus independent random walks* (November 2026). *Proof.* The representation occurs in the functions `f(x_1,...,x_k)` of `k` different places whose sum over the free places of each card is 0. Extend `f` by 0 to all `k`-tuples. Each card then pays the full gap, together at least `k(1-c)|f|²`. The extension has added at most `|f|²` times the largest value of `<1_A,Q1_A>` for sets `A` of `k` places, which is at most `ck + (1-c)k²/N`. The exchanges of two of the `k` cards are `>= 0` and can be dropped. ∎

## 3. Every network

**Lemma** (J. Hermon, G. Kozma, J. Salez, arXiv:2609.31187; Alon uses it in the same way). For `P` as in the theorem and `p_t = exp(-t(1-P))`, `L_{p_t} <= t L_P` in every representation.

*Proof.* The octopus inequality of Caputo, Liggett and Richthammer at the place `x`, with the rates `P(x,y)`, `y != x`, multiplied by their sum `1 - P(x,x)`, says

    (1-P(x,x)) sum_{y != x} P(x,y)(1-τ_xy)  >=  sum_{y<z, both != x} P(x,y)P(x,z)(1-τ_yz).

Sum over `x`. On the left `1-τ_xy` gets the factor `P(x,y)(2 - P(x,x) - P(y,y))`, on the right `1-τ_yz` gets `P²(y,z) - P(y,z)(P(y,y)+P(z,z))`. The terms with `P(x,x)` and `P(y,y)` cancel, and `L_{P²} <= 2 L_P` is left. Applied `m` times to `p_{t/2^m}` this gives `L_{p_t} <= 2^m L_{p_{t/2^m}}`, and the right side tends to `t L_P` for `m -> infinity`. ∎

Now let `λ_2 > 0`; for `λ_2 = 0` there is nothing to prove. `p_t` is symmetric with entries `>= 0` and row sums 1, and its eigenvalues except one eigenvalue 1 lie in `[0,c]` for `c = exp(-λ_2 t)`. So `L_P >= λ_2 L_{p_t}/log(1/c)` for every `0 < c < 1`. Let `y = k/N`.

* *`y <= 0.785`.* Take `c = 0.025`, `log(1/c) < 3.689`. By (2) `L_P >= λ_2 k (0.95 - 0.975y)/3.689`, and `0.95 - 0.975·0.785 > 0.1846 > 3.689/20`.
* *`y >= 0.715`.* Take `c = 0.0015`, `log(1/c) < 6.5024`, and `K = 0.55`. Then `b <= 0.0815 + 0.1659 + 0.0025 < 0.25`, and by (1) `L_P >= λ_2 N (y - 0.25)/13.005`. This is at least `λ_2 N y/20`, because `6.995y >= 5.0013` for `y >= 0.715`.

The two ranges cover everything. ∎
