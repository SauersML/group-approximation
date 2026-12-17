---
rg: 2
id: unbounded-spins-never-settle-proof
kind: route
title: "The crystal averages the gambles with the weights of a random walk, and such averages have a logarithmic beat"
target: unbounded-spins-never-settle
requires: []
---

*16 December 2026. Written by one AI agent; checked step by step by a second one, by no human expert.*

The notation is that of the claim.

## Proof

Let `p_t(x)` be the transition probability of the simple random walk on `Z^d` with jump rate 1, from 0 to `x`.

**1. Linear.** `ψ_0(t) = Σ_x p_t(x) ψ_x(0) + N_t`, with `N_t` Gaussian, independent of the start, of variance
`2 ∫_0^t Σ_x p_s(x)^2 ds = ∫_0^(2t) p_u(0) du`, which tends to `G(0,0) < infinity`, as `d >= 3`. The sum converges almost surely:
`|ψ_x(0)| <= |x|^(d+1)` for all but finitely many `x`, and `p_t(x)` decays faster than any power. With the characteristic function
`χ` of the start, `E exp(ikψ_0(t)) = exp(-k^2 Var(N_t)/2) Π_x χ(k p_t(x))`.

**2. The game.** Let `F(v) = (1 - cos v)/(2v)` for `v > 0`. Then `0 <= F(v) <= min(v/4, 1/v)`. For `u ≠ 0`

    1 - χ(u) = Σ_(j>=0) 2^(-j-1) (1 - cos(2^j u)) = |u| Σ_(j>=0) F(2^j |u|) = |u| h(log2|u|) + O(u^2),

where `h(s) = Σ_(j in Z) F(2^(j+s))` is continuous, positive and has period 1; the terms with `j < 0` add up to at most `u^2/4`.
Hence `-log χ(u) = |u| h(log2|u|) + O(u^2)` for small `u`.

**3. Sum over the sites.** As `sup_x p_t(x) -> 0` and `Σ_x p_t(x)^2 -> 0`,

    - Σ_x log χ(k p_t(x)) = |k| Σ_x p_t(x) h( log2|k| + log2 p_t(x) ) + o(1).

Let `X` have the law `p_t`. By the local limit theorem `p_t(X)` divided by `(d/2πt)^(d/2) exp(-d|X|^2/2t)` tends to 1 in
probability, and `d|X|^2/2t` tends in law to a variable `Q` with the Gamma law of parameter `d/2`. As `h` is uniformly continuous
and periodic, the sum is `K(log2|k| - (d/2) log2 t) + o(1)` with

    K(s) = E h( s + (d/2) log2(d/2π) - Q log2(e) ).

**4. `K` is not constant.** Put `τ = 2πn/ln 2` with `n ≠ 0`. The Fourier coefficient of `h` is

    h^(n) = (1/(2 ln 2)) ∫_0^infinity (1 - cos v) v^(-2-iτ) dv = (1/(2 ln 2)) Γ(-1-iτ) sin(iπτ/2),

by `∫_0^infinity (1 - cos v) v^(-1-a) dv = -Γ(-a) cos(πa/2)` for `0 < Re a < 2` with `a = 1 + iτ`. It is not 0, since `Γ` has no zeros. The
coefficient of `K` is `h^(n)` times a number of absolute value 1 times `E exp(-iτQ) = (1 + iτ)^(-d/2)`, so it is not 0. []

*Size of the beat:* for `h` the first Fourier coefficient is about 3 percent of the mean, for `K` it is smaller by the factor
`|1 + 9.06 i|^(-d/2)`, about 1/27 for `d = 3`. Small, but it does not decay with time.

**The limit points.** Along times with `(d/2) log2 t -> s` modulo 1 the local law tends to a mixture of the equilibrium states of
mean `m`, where `m` is random with the characteristic function `exp(-|k| K(log2|k| - s))`. (The part of the start in
`ψ_x(t) - ψ_0(t)` tends to 0, because `Σ_z |p_t(z-x) - p_t(z)| -> 0` and `-log χ(u) <= C|u|`.)
