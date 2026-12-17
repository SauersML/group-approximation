---
rg: 2
id: monotone-systems-mix-in-n-log-n-relaxation-times-proof
kind: route
title: "From all plus the density stays increasing; leaving an up-set lowers the total spin by exactly 2, so the total spin forgets the start at rate gap/n"
target: monotone-systems-mix-in-n-log-n-relaxation-times
requires: [no-update-order-beats-the-relaxation-time]
---

Notation as on the page of the claim. The page named under `requires` is used only for the example and the corollary.

`P` is self-adjoint in `L^2(μ)`. Let `γ = 1/t_rel(P)` be its gap, `<f, g> = Σ_x μ(x) f(x) g(x)`, `Cov` the covariance under `μ`, and

`E(f, g) = <f, (1 - P) g> = (1/2) Σ_(x,y) μ(x) P(x,y) (f(x) - f(y)) (g(x) - g(y))`.

So `E(f, f) >= γ Var f`. Let `M = Σ_v σ_v`.

**1. Up-sets.** Let `U` be an up-set: if `x` is in `U` and `y >= x`, then `y` is in `U`. Then

`(1)  E(1_U, M) >= (γ/n) Cov(1_U, M)`.

*Proof.* A step changes at most one spin. If it leads from `x` in `U` to `y` outside `U`, then `y >= x` is impossible, so one spin goes from `+1` to `-1` and `M(x) - M(y) = 2`. Therefore `E(1_U, M) = 2 E(1_U, 1_U) >= 2 γ μ(U) (1 - μ(U))`. On the other side, `Cov(1_U, M) = μ(U) (1 - μ(U)) (E[M | U] - E[M | not U]) <= 2 n μ(U) (1 - μ(U))`. (For `U` empty or everything, both sides of (1) are 0.)

**2. The start "all plus".** Let `ν_t` be the law after `t` steps from all plus and `ρ_t = ν_t/μ`. `ρ_0` is increasing. By reversibility `ρ_(t+1) = P ρ_t`, and `P` maps increasing functions to increasing functions, because `μ` is monotone. So `ρ_t` is increasing, every set `U_s = {ρ_t > s}` is an up-set, and `ρ_t = ∫_0^∞ 1_(U_s) ds`. Let `a_t = E_(ν_t) M - E_μ M = Cov(ρ_t, M)`. Integrating (1) over `s`,

`a_t - a_(t+1) = <ρ_t, (1 - P) M> = E(ρ_t, M) >= (γ/n) Cov(ρ_t, M) = (γ/n) a_t`.

So `a_t <= (1 - γ/n)^t a_0`. In the same way, with plus and minus exchanged, `b_t = E_μ M - E_(ν'_t) M <= (1 - γ/n)^t b_0` for the law `ν'_t` after `t` steps from all minus. Here `a_0 + b_0 = 2n`.

**3. Every start.** Run the chains from all starts with the same random choices so that the order is kept; this is possible because `μ` is monotone. If the chains from all plus and all minus, `X^+` and `X^-`, agree at time `t`, then all agree. So the distance to `μ` after `t` steps is, from every start, at most

`Pr(X^+_t ≠ X^-_t) <= Σ_v Pr(X^+_t(v) > X^-_t(v)) = (1/2) (E M(X^+_t) - E M(X^-_t)) = (a_t + b_t)/2 <= n (1 - γ/n)^t <= n e^(-γ t/n)`.

This is at most `1/4` as soon as `t >= (n/γ) log(4n)`. QED

Steps 1 and 2 use only that the chain is reversible, maps increasing functions to increasing functions and changes one spin at a time.

# The factor n is needed

Take the path `1, ..., n` with coupling `J = 10 log n`, a field `2 log n` towards plus at the vertices `2, ..., n` and `20 log n` at vertex `1`: `μ(σ) ∝ exp(J Σ σ_i σ_(i+1) + Σ h_i σ_i)`. It is monotone.

*Relaxation time.* Update the vertices in the order `1, ..., n`, from any start. Vertex `1` gets a total field of at least `10 log n`. Vertex `i > 1`, if `i - 1` is already plus, gets at least `2 log n`. A spin in a total field `H` becomes minus with probability at most `e^(-2H)`. So after one sweep all spins are plus, except with probability at most `n · n^(-4) = n^(-3)`. As `μ` is preserved by the sweep, `μ` also gives all plus a probability of at least `1 - n^(-3)`. So `t_mix(P_α) = 1` for `n >= 2`, and `t_rel(P) <= 20 n` by the theorem of `no-update-order-beats-the-relaxation-time`.

*Mixing time.* Start random updates from all minus. As long as vertex `i > 1` and its neighbours are minus, an update of `i` gives plus with probability at most `n^(-16)`: the total field is `-18 log n` for `1 < i < n` and `-8 log n` for `i = n`. So during `n^2` steps, except with probability at most `n^(-14)`, no vertex `i > 1` turns plus while all its neighbours are minus. Suppose that this is so, and let `T_i` be the first time at which `i` is plus. Then `T_i > T_(i-1)` for all `i > 1`, up to time `n^2`. Indeed, take the first time at which some `i > 1` becomes plus although `i - 1` never was. Then `i + 1` was never plus either, since otherwise the rule would have failed earlier, at `i + 1`. So `i` and its neighbours were minus, which we excluded. Let `S_1 = 0` and let `S_i` be the first time after `S_(i-1)` at which vertex `i` is chosen. Vertex `i` is chosen at time `T_i`, and `T_i > T_(i-1) >= S_(i-1)`, so `T_i >= S_i` by induction. It does no harm if a vertex turns minus again. `S_n` is a sum of `n - 1` independent waiting times with mean `n` each. The sum has mean `n (n-1)` and variance at most `n^3`. So by Chebyshev it is larger than `n^2/2` with probability tending to 1, while under `μ` vertex `n` is plus with probability at least `1 - n^(-3)`. So `t_mix(P) >= n^2/2` for large `n`.

# The corollary

`n t_mix(P_α) >= t_rel(P)/20` for every order, by the theorem quoted above, and `t_mix(P) - 1 <= n log(4n) t_rel(P)`.
