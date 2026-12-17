---
rg: 2
id: coloured-cards-on-the-hypercube-mix-abruptly-proof
kind: route
title: "Hypercontractivity of one card bounds how often k cards are neighbours, and the comparison with the heat kernel then loses nothing"
target: coloured-cards-on-the-hypercube-mix-abruptly
requires: []
---

Notation: `τ_ij` is the transposition of `i` and `j`; `L_Q = sum_{i<j} Q(i,j)(1 - τ_ij)`; `P_t = exp(t(P-1))`; `S^λ` is the irreducible representation of `S_N` for the partition `λ`, `d_λ` its dimension, `γ_λ(Q)` the smallest eigenvalue of `L_Q` on it. Throughout `k = N - λ_1`.

**Three facts used.**

1. (Hermon, Kozma, Salez, Proposition 3) `L_{P_t} <= t L_P` in every representation. So `γ_λ(P) >= γ_λ(P_t)/t`.
2. (Alon, Lemma 5.3) Let `Q` be symmetric and stochastic with nonnegative eigenvalues, the largest one below 1 being `y`. If `λ_1 = N - k` with `k >= 1`, then

       γ_λ(Q) >= k(1 - y) - c_k(Q),     c_k(Q) = max over sets B of k places of the sum of Q(i,j) over i != j in B.

   *Proof.* `S^λ` lies in the space of functions `f` of `k` different places for which the sum over each single place is zero. Extended by zero, `f` lies in the `k`-th tensor power of the mean-zero functions, where `k` independent walks have energy at least `k(1-y)|f|²`. The energy for `L_Q` differs only for pairs of occupied places: the independent walks pay `2 Q(x_i,x_j) f(x)²` for each pair, the exchange pays at least 0 in total.
3. (Gross) `|P_s f|_2 <= |f|_p` for `p = 1 + exp(-4αs)`, norms with respect to the uniform probability.

**Lemma.** For a set `B` of `k` places, `sum_{i,j in B} P_t(i,j) <= k (k/N)^θ` with `θ = tanh(αt)`.

*Proof.* The left side is `N |P_{t/2} 1_B|_2² <= N |1_B|_p² = N (k/N)^{2/p}` with `p = 1 + exp(-2αt)`, and `2/p - 1 = tanh(αt)`. ∎

## Upper bound

Let `X` be the set of colour patterns with the given numbers `c = (c_1,...,c_r)`. As a representation of `S_N` the functions on `X` are the sum of the `S^λ` with multiplicity `K_{λc}`, the Kostka number. The projection onto the part of type `λ` commutes with `S_N`, which acts transitively on `X`; so its kernel has the constant diagonal `K_{λc} d_λ/|X|`. Hence from every start

    χ²(T)  <=  sum_{λ != (N)} K_{λc} d_λ exp(-2T γ_λ(P)).

Only shapes with at most `r` rows occur. For these, `d_λ <= binom(N,k) f_λ`, where `f_λ <= r^k` counts the standard tableaux of `λ` without its first row; the number of shapes with given `k` and the Kostka numbers `K_{λc}` are at most `(k+1)^{C_r}` (a semistandard tableau with entries at most `r` is given by the numbers of each entry in each row; those in the first row follow from the others and from `c`). So the sum of `K_{λc} d_λ` over all `λ` with `λ_1 = N - k` is at most `(C_r N)^k/k!` with another constant `C_r`.

Let `a > 0` with `α t_rel >= a`, let `T = (1+δ)/2 · t_rel log N` with `0 < δ < 1`, and `t = u t_rel` with `u` fixed below.

*Low layers, `k <= κN`.* By 1, 2 and the Lemma, with `θ >= tanh(au)`,

    γ_λ(P) >= (k/t_rel) ( (1 - e^{-u})/u - κ^θ/u ).

Choose `u` so small that `(1 - e^{-u})/u >= 1 - δ/8`, then `κ` so small that `κ^{tanh(au)} <= uδ/8`. Then `2T γ_λ(P) >= (1+δ)(1 - δ/4) k log N >= (1 + δ/2) k log N`. These layers contribute at most

    sum_{k>=1} (C_r N^{-δ/2})^k / k!  ->  0.

*High layers, `k > κN`.* Shapes with at most `r` rows have `λ_1 >= N/r`, so `k/N <= 1 - 1/r`. Take `Q = P_t` with `t = t_rel log(4r)`. Its eigenvalues below 1 are at most `y = 1/(4r)`, and so `sum_{i,j in B} Q(i,j) <= k²/N + yk`. By 1 and 2 `γ_λ(P) >= k (1 - 2y - k/N)/t >= k/(2r log(4r) t_rel)`. So `exp(-2T γ_λ(P)) <= exp(-c_r κ N log N)`, while the sum of all `K_{λc} d_λ` is `|X| <= r^N`. The contribution tends to 0. ∎

## Lower bound for tori

For the walk on a product of `d` equal factors, with rate `1/d` in each, both `λ_2` and `α` are `1/d` times their values for one factor. For the cycle of length `n` the ratio `α/λ_2` is bounded below for all `n >= 2` (Diaconis and Saloff-Coste). So the upper bound applies, for all `n` and `d`.

Let `g(x) = cos(2π x_1/n)` (for `n = 2` this is `±1`). It is an eigenfunction for `λ_2`, has mean 0, `|g| <= 1`, and its mean square is at least `1/2`. Let the colour in the theorem have `k` cards, `ϱN <= k <= (1-ϱ)N`. Put them on the `k` places with the largest values of `g`; let `A` be this set. Then `sum_A g >= c_ϱ N` with `c_ϱ > 0`: since the mean is 0, the averages of `g` over `A` and over its complement have opposite signs or vanish, and their difference is bounded below because `g` has variance at least `1/2` and is bounded.

Let `F(t)` be the sum of `g` over the places of these `k` cards at time `t`. Its mean is `exp(-λ_2 t) sum_A g`. Its variance is at most `2k`: write it as the sum over the cards `x` of `g(σ_t(x))`; the conditional mean given time `s` is a martingale in `s` whose jump at an exchange of the cards `x` and `y` is the sum of the two jumps that belong to `x` and `y`; the square of a sum is at most twice the sum of the squares; so the variance is at most twice the sum of the variances of the single cards. In equilibrium the mean is 0, and the variance is at most `2k` too, by letting `t -> infinity`. At time `t = (1-δ)/2 · t_rel log N` the mean is at least `c_ϱ N^{(1+δ)/2}`, much more than `sqrt N`. By Chebyshev's inequality the total variation distance tends to 1. ∎
