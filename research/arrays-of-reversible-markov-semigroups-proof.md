---
rg: 2
id: arrays-of-reversible-markov-semigroups-proof
kind: route
title: "Chapman-Kolmogorov removes the noise of each single pair from an exchangeable array; what is left is a semigroup of kernels"
target: arrays-of-reversible-markov-semigroups
requires: [finite-reversible-chains-compactify-to-markov-semigroups]
---

Page 1 is `finite-reversible-chains-compactify-to-markov-semigroups`. All times are rational.

## 1. The arrays have the properties

Let `X_ij(t) = p(V_i,V_j;t)` for a Markov semigroup with finite trace. Properties 1 to 3 are clear. Given `V_i` and `V_j`, the terms with `k ≠ i, j` in 4 and 5 are independent with means `∫ p(V_i,z;t) dμ(z) = 1` and `∫ p(V_i,z;s) p(z,V_j;t) dμ(z) = p(V_i,V_j;s+t)`, which are finite. The at most two other terms, divided by `n`, tend to 0. So 4 and 5 hold by the law of large numbers.

## 2. The properties are enough (A)

By the theorem of Aldous, Hoover and Kallenberg (O. Kallenberg, *Probabilistic Symmetries and Invariance Principles*, 2005, chapter 7), 1 and 2 allow us to assume

`X_ij = f(ξ_i,ξ_j,ζ_ij)` for `i ≠ j`, and `X_ii = f'(ξ_i)`,

with independent uniform `ξ_i` and `ζ_ij = ζ_ji` in `[0,1]`. All `X_ij` are functions of `t`.

**The noise disappears.** Let `i ≠ j`. Given `ξ_i, ξ_j, ζ_ij`, the terms of 5 with `k ≠ i, j` are independent, non-negative and with one law, which depends only on `ξ_i, ξ_j`. By the law of large numbers their averages tend to the conditional mean, and by 5 this is `X_ij(s+t)`. So `X_ij(s+t)` is almost surely a function of `ξ_i, ξ_j`. Each time is a sum `s+t`, so we may write `X_ij(t) = f_t(ξ_i,ξ_j)`, with `f_t` symmetric and `≥ 0`, and 4, 5 say

`∫ f_t(x,z) dz = 1`, `∫ f_s(x,z) f_t(z,y) dz = f_(s+t)(x,y)`, `∫ f_t(x,z)^2 dz = X_ii(2t)` for `x = ξ_i`,

almost everywhere. By the last equation and 3, `∫∫ f_t^2 = E X_11(2t) < ∞`.

**The semigroup.** So the operators `T_t` with kernels `f_t` are symmetric Hilbert-Schmidt operators on `L^2[0,1]`, they preserve positivity and 1, and `T_s T_t = T_(s+t)`. As `T_t = T_(t/2)^2`, they are positive operators, and by uniqueness of positive roots `T_t = T_1^t`. We define `T_t` by this formula for all real `t > 0`; these are strong limits of `T_s`, `s` rational. For `t -> 0` the `T_t` converge strongly to the projection `Q_0` onto the closure of the range of `T_1`. `Q_0` preserves positivity and 1, so as in section 1 of page 1 its range is `L^2` of a σ-algebra, and `Q_0` is the conditional expectation. Let `(S,μ)` be the standard probability space of this σ-algebra, with the map `π: [0,1] -> S`. Since `T_t = Q_0 T_t Q_0`, there is a Markov semigroup `P` on `L^2(μ)`, strongly continuous also at `t = 0`, with densities `p` such that `f_t(x,y) = p(π(x),π(y);t)` almost everywhere. With `V_i = π(ξ_i)` we get `X_ij(t) = p(V_i,V_j;t)` for `i ≠ j`, and `X_ii(2t) = ∫ p(V_i,z;t)^2 dμ(z) = p(V_i,V_i;2t)`. The mean of this is the trace. Uniqueness is part of Theorem A of page 1.

**Without property 2.** By the same theorem `X` is a mixture of arrays with 1 and 2. For almost each of them 3, 4 and 5 hold, along a subsequence of `n`, which is enough above. So `X` is a mixture of arrays of semigroups. The converse is clear.

## 3. Limits (B)

**The bounds.** Let `X` be the array of `P`, with trace at most `g`. We write `p(x,y)` for `p(x,y;t)` where the time is clear.

*First bound.* The average has mean 1 and variance at most `E X_12(t)^2/m = E X_11(2t)/m`.

*Second bound.* Let `K = m^(1/4)`, and call `z` *bad* if `p(z,z;2s) > K` or `p(z,z;2t) > K`. By Markov's inequality the bad points have measure at most `(g(2s)+g(2t))/K`. For fixed `z`, `∫∫ p(x,z;s) p(z,y;t) dx dy = 1`. So the bad `z` contribute at most `(g(2s)+g(2t))/K` in mean to the average, and as much to the integral `p(x,y;s+t)`. For the good `z` the variance of the average is, in the mean over `x` and `y`, at most `(1/m) ∫_good p(z,z;2s) p(z,z;2t) dμ(z) ≤ K^2/m`. Together at most `K m^(-1/2) + 2(g(2s)+g(2t))/K`.

*Third bound.* Let `L = m^(1/7)`, `K = L^3`, `A = {x : p(x,x;t) ≤ L}`, `B = {z : p(z,z;t) > K}`. Then `μ(A^c) ≤ g(t)/L` and `μ(B) ≤ g(t)/K`. Recall `p(x,z;t)^2 ≤ p(x,x;t) p(z,z;t)`. So

`∫_A ∫_B p(x,z;t)^2 ≤ L^(1/2) ∫_B p(z,z;t)^(1/2) ∫ p(x,z;t) dμ(x) dμ(z) ≤ L^(1/2) μ(B)^(1/2) g(t)^(1/2) ≤ g(t) (L/K)^(1/2) = g(t)/L`.

This bounds the mean contribution of `z ∈ B`, on the event `V_1 ∈ A`, both to the average and to the integral `p(x,x;2t)`. For `z` outside `B` and `x ∈ A` the variance of the average is at most `(1/m) ∫ LK p(x,z;t)^2 dμ(z) = LK p(x,x;2t)/m ≤ L^2 K/m`, with root `L^(5/2) m^(-1/2) = m^(-1/7)`. Altogether at most `g(t)/L + 2g(t)/L + m^(-1/7)`.

**Compactness.** Let `X^n` be arrays with 1 to 5 and `E X^n_11(t) ≤ g(t)`. By 3 and `E X^n_12(t) = 1` their laws are tight, so a subsequence converges in distribution to an array `X`. Properties 1 and 2, and symmetry and positivity, survive. All other statements have the form "the mean of a non-negative continuous function of finitely many entries is at most a constant": `E X_11(t) ≤ g(t)` and the three bounds. Such inequalities survive limits in distribution. For `m -> ∞` the bounds give 4, and 5 for all `s, t` if `i ≠ j`, and for `s = t` if `i = j`. QED

For a finite reversible chain all `p(x,y;t)` are finite, so its array has the properties 1 to 5, by section 1.

## 4. Large times only (C)

**The example.** On three states let `T_t = e^(-tL)` with `L v(x) = Σ_y w_xy (v(x)-v(y))`, `w_12 = w_23 = 1`, `w_13 = -1/4`. The eigenvectors are `(1,1,1)`, `(1,0,-1)`, `(1,-2,1)` with eigenvalues `0`, `1/2`, `3`. So the entry between the states 1 and 3 is `1/3 - e^(-t/2)/2 + e^(-3t)/6`. It is negative for small `t`, as its derivative at 0 is `-1/4`, and positive for `t ≥ 1`. The entries between neighbours are `(1 - e^(-3t))/3 > 0`, and those on the diagonal are positive. With the uniform distribution the array of `3T_t`, `t > 1`, satisfies 1 to 5. A Markov semigroup with this array would be isomorphic to `(T_t)`: the uniqueness proof in section 3 of page 1, for times `t > 2`, does not use that `T_t` preserves positivity for small `t`, and the spectral theorem gives the other times. But `T_t` does not preserve positivity for small `t`.

**Property 6 is necessary.** Let `P` be a Markov semigroup with finite trace for `t > 2θ`. Such sums `q_j` exist by the theorem of Stone and Weierstrass, since the powers `x^t`, `t > θ` rational, span an algebra that separates the points of `[0,1]` and vanishes only at 0. Given `V_k`, `k ∈ K`, `F` and `H` are functions of `V_1` and of `V_2`. The mean in 6 is the mean over these `V_k` of `<F, q_j(P_1) H>`. As the spectrum of `P_1` lies in `[0,1]`, `‖P_s - q_j(P_1)‖ ≤ 1/j`; and `<F, P_s H> ≥ 0`.

**And enough.** Let `f_t(ξ_i,ξ_j)` be the conditional mean of `X_ij(t)`, `t > θ`, given `ξ_i` and `ξ_j`. As in section 2, 5 shows that `X_ij(t) = f_t(ξ_i,ξ_j)` for `t > 2θ`, and that the operators `T_t` with kernels `f_t`, `t > θ`, satisfy `T_s T_t = T_(s+t)`. They are symmetric and preserve positivity and 1, and `∫∫ f_t^2 ≤ E X_12(t)^2 = E X_11(2t) < ∞`. As `T_t^3 = (T_(3t/2))^2` is a positive operator, so is `T_t`. By uniqueness of positive roots there is one positive operator `T_1` with `T_t = T_1^t` for all `t > θ`; its norm is 1. We define `T_s = T_1^s` for all `s > 0`.

*There is no noise for `θ < t ≤ 2θ` either.* Suppose that `X_ij(t) = f_t(ξ_i,ξ_j)` is known for all `t > c`, where `θ < c ≤ 2θ`. Let `t > (c+θ)/2`. Then `2t = s+s'` with `s > c` and `s' > θ`. By 5 for `i = j`, once with `t, t` and once with `s, s'`, `E X_12(t)^2 = E X_11(2t) = E X_12(s)X_12(s') = ∫∫ f_s f_(s')`, the last step because `X_12(s)` has no noise. This is the trace of `T_s T_(s') = T_t^2`, so it is `∫∫ f_t^2`. So `X_12(t)` has conditional variance 0. So `c` can be replaced by `(c+θ)/2`, and by repetition by each number above `θ`.

Now `X_ii(2t) = ∫ f_t(ξ_i,z)^2 dz` for all `t > θ`, and the rest of section 2 applies as soon as `T_s` preserves positivity for each rational `s > 0`.

Fix `s`, and `F, H` as in 6. For fixed values `ξ_k`, `k ∈ K`, they are functions `F_ξ(x)`, `H_ξ(y)`. If `J ≥ 0` is a bounded continuous function of finitely many `X_kl(t)` with `k, l ≥ 3`, then 6 for `F·J` and `H`, with a larger `K`, gives for `j -> ∞` that `E[J · <F_ξ, T_s H_ξ>] ≥ 0`. So the conditional mean of `<F_ξ,T_s H_ξ>`, given all `X_kl` with `k, l ≥ 3`, is `≥ 0`. But `<F_ξ,T_s H_ξ>` is a function of these `X_kl`: it is the limit for `j -> ∞` of `<F_ξ, q_j(T_1) H_ξ>`, and this is by the law of large numbers the limit of the averages over `i ≠ i'` in `{3,...,n}` without `K`, of `F` with row `i` in place of row 1, times `H` with row `i'` in place of row 2, times `Σ_l c_jl X_(ii')(t_jl)`. So `<F_ξ,T_s H_ξ> ≥ 0` for almost every sequence `ξ`.

For almost every sequence `(ξ_k)` the functions `x -> f_t(x,ξ_k)`, `t > θ`, generate, up to null sets, the σ-algebra that is generated by the functions in the range of the `T_t`: for bounded `h` the averages `(1/n) Σ_k f_t(·,ξ_k) h(ξ_k)` tend to `T_t h` in `L^2`, and countably many `h` are enough. So the functions `F_ξ`, from a countable set of functions `F`, are dense in the non-negative functions of `L^2` of this σ-algebra, and `T_s` preserves positivity there. Functions that are orthogonal to this `L^2` are orthogonal to the range, so `T_s` maps them to 0. So `T_s f = T_s E(f | σ-algebra) ≥ 0` for all `f ≥ 0`. And `T_s 1 = 1`. QED

**Status (2026-12-17).** Written by an AI agent. Refereed by a second AI agent, who read every line, found the proofs correct and asked for small changes; they are made here. No human expert has looked at it yet.
