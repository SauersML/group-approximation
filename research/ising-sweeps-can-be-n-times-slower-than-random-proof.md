---
rg: 2
id: ising-sweeps-can-be-n-times-slower-than-random-proof
kind: route
title: "Count the crossings of the pass per sweep and per random update; and fit random updates into sweeps by censoring"
target: ising-sweeps-can-be-n-times-slower-than-random
requires: []
---

Notation as on the claim page. For a vertex `v` let `P_v` be the operator "redraw `σ_v` given the rest". It is the orthogonal projection of `L^2(μ)` onto the functions that do not depend on `σ_v`. So `P = (1/n) Σ_v P_v` is self-adjoint with all eigenvalues in `[0,1]`. For real `f` let `E(f) = <f, (1-P) f> = Σ_e Q(e) (Δ_e f)^2`, the sum over unordered pairs `e = {x,y}` that differ in one spin, with `Q(e) = μ(x) P(x,y)` and `Δ_e f` the difference of `f` along `e`.

# Theorem 1

Let `m` be odd, `n = 2m`, `β >= log n`. A configuration is a pair `(λ, ρ)` of configurations of the left and the right side, with sums `s` and `r`, both odd. Its weight is `exp(β s r)/Z`. Let `N` be the binomial coefficient `C(m, (m-1)/2)`. It is the number of configurations of one side with sum `1`, and also of those with sum `-1`, and `N >= 2^m/(m+1)`. Put

`q = N^2 e^(-β) / Z`.

This is the probability of `{s = -1, r = 1}`. Let `+` and `-` also denote the two constant configurations.

**1. Sweeps cross rarely.** Let `A = {r > 0}`, so `μ(A) = 1/2`. Start a sweep in equilibrium. Redrawing the left side gives `(λ', ρ)`, again distributed as `μ`; redrawing the right side gives `ρ'`, which has the same law as `ρ` given `λ'`. If `r > 0 > r'`, then either `s' > 0 > r'` or `s' < 0 < r`. So

`Pr(r > 0 > r') <= 2 μ(s > 0 > r)`.

The number of configurations of one side with a given sum is at most `N`, and all of them are `2^m`. So

`μ(s > 0 > r) <= (N^2 e^(-β) + 4^m e^(-3β)) / Z <= 2q`,

because every term with `(s, r) ≠ (1, -1)` has `s r <= -3`, and `4^m e^(-2β) <= N^2 (m+1)^2 / n^2 <= N^2`. So the flow from `A` to its complement in one sweep is at most `4q`, and the bottleneck ratio of `A` is at most `8q`. By the bottleneck bound (Levin, Peres and Wilmer, Theorem 7.4, valid without reversibility)

`t_mix(P_α) >= 1/(32 q)`.

*From all plus.* Below we see `μ(+) >= 1/4`. So from `+` the probability that `r` changes from positive to negative during the first `k` sweeps is at most `4 · 4qk`. For `k <= 1/(100 q)` it is below `1/5`, while `μ(r > 0) = 1/2`. So `t_mix^+(P_α; 1/4) >= 1/(100 q)`.

**2. Random updates: going down to `+` or `-` is fast.** For `x = (λ, ρ)` let `g_x` be the constant configuration with the sign of `s`. Let `Γ_x` be this path from `x` to `g_x`: first turn the wrong spins on the right side one by one in a fixed order of the vertices, then the wrong spins on the left side. During the first part a turned spin has field of size at least 1 in the direction of its new sign, since `s` is odd. During the second part the field is `± m`. So each step multiplies `μ` by at least `e^(2β) >= n^2`, and each step `y -> y'` has `P(y, y') >= 1/(2n)`, so `Q >= μ(y)/(2n)`.

Fix an edge `e = (y, y')`. If `Γ_x` uses `e` as its step number `j+1`, then `μ(x) <= n^(-2j) μ(y)`, and `x` arises from `y` by turning `j` spins, so there are at most `n^j` such `x`. So `Σ_(x : e in Γ_x) μ(x) <= μ(y) Σ_j n^(-j) <= 2 μ(y)`. The paths have at most `n` steps. By Cauchy-Schwarz

`(2.1)  Σ_x μ(x) (f(x) - f(g_x))^2 <= n Σ_e (Δ_e f)^2 · 2 μ(y_e) <= 4 n^2 E(f)`.

The same count gives `1 = Σ_x μ(x) <= 2 (μ(+) + μ(-))`, so `μ(+) = μ(-) >= 1/4`.

**3. Random updates: crossing.** We show, for every `f`,

`(3.1)  (f(+) - f(-))^2 <= 96 E(f)/q`.

Draw `z` uniformly from the `N^2` configurations with `(s, r) = (-1, 1)`. Turn a uniformly chosen minus spin on the left: `y` with sums `(1, 1)`. Turn, in `z`, a uniformly chosen plus spin on the right: `y'` with sums `(-1,-1)`. Then

`f(+) - f(-) = [f(+) - f(y)] + [f(y) - f(z)] + [f(z) - f(y')] + [f(y') - f(-)]`,

so `(f(+) - f(-))^2` is at most `4` times the sum of the means of the four squares.

*Middle terms.* The pair `(z, y)` is uniform on `N^2 (m+1)/2` edges. In `z` the field on the left side is `r = 1`, so `Q >= e^(-β)/(2 n Z)` on these edges. So the mean of `(f(y) - f(z))^2` is at most `(2/(N^2 (m+1))) · 2 n Z e^β E(f) = 4n E(f) / ((m+1) q) <= 8 E(f)/q`. The same holds for `y'`.

*Outer terms.* By symmetry `y` is uniform on the `N^2` configurations with sums `(1,1)`. Each has weight `e^β/Z` and `g_y = +`. So by (2.1) the mean of `(f(+) - f(y))^2` is at most `(Z e^(-β)/N^2) · 4 n^2 E(f) = 4 n^2 e^(-2β) E(f)/q <= 4 E(f)/q`. The same holds for `y'`.

The sum is `4 (8 + 8 + 4 + 4) E(f)/q = 96 E(f)/q`.

**4. Relaxation time.** Let `x, x'` be independent with law `μ`. Then `2 Var f` is the mean of `(f(x) - f(x'))^2`, which is at most `3` times the mean of `(f(x) - f(g_x))^2 + (f(g_x) - f(g_(x')))^2 + (f(g_(x')) - f(x'))^2`. By symmetry `g_x ≠ g_(x')` has probability `1/2`. So

`2 Var f <= 3 (4 n^2 + 48/q + 4 n^2) E(f)`, and `t_rel(P) <= 12 n^2 + 72/q`.

**5. Mixing time.** Since `Z >= 2 e^(β m^2)` and `N <= 2^m`,

`1/q >= 2 n^(m^2+1) / 4^m`.

So `n^2 <= C_1/q` and `n (2n)^n <= C_1/q` for an absolute `C_1`: the exponent `m^2 + 1` beats `2m + 1` for `m >= 3`, up to a constant for small `m`. Let `τ` be the time at which `P` hits `{+, -}`. From any `x` the chain follows `Γ_x` during its next steps with probability at least `(2n)^(-n)` (after arriving we need nothing more), so `E_x τ <= n (2n)^n <= C_1/q`.

From `+`, since the eigenvalues of `P` lie in `[0,1]` and `μ(+) >= 1/4`, the distance to `μ` after `t` steps is at most `(1/2) μ(+)^(-1/2) e^(-t/t_rel) <= e^(-t/t_rel)`; the same from `-`. The distance to `μ` never grows. So from any `x`, with `a = 8 C_1/q` and `b = 3 t_rel(P)`, the distance after `a + b` steps is at most `Pr_x(τ > a) + e^(-3) <= 1/8 + 1/16 < 1/4`. So `t_mix(P) <= C_2/q` with an absolute `C_2`.

Together with step 1, `n t_mix(P_α) >= n/(32 q) >= (n/(32 C_2)) t_mix(P)`. QED

# Theorem 2

**Censoring (Peres and Winkler).** For the ferromagnetic Ising model, start from all plus and perform the updates at `v_1, ..., v_T`. The law obtained has an increasing density with respect to `μ`. Leaving out some of the updates gives a law that is stochastically larger.

**Few levels.** Let `w = (v_1, ..., v_T)` be independent uniform vertices. A *chain* is a sequence of times `i_1 < i_2 < ...` such that successive vertices are equal or adjacent. The expected number of chains of length `k` is at most `C(T,k) n (Δ+1)^(k-1) n^(-k) <= n (e (Δ+1) T/(k n))^k`. If `k >= e^2 (Δ+1) T/n`, this is at most `n e^(-k)`. Let `k` be the smallest integer that is at least `e^2 (Δ+1) T/n + log(16 n)`. Then with probability at least `15/16` there is no chain of length `k`. Call such `w` good.

**A good sequence fits into `k` sweeps.** Give the update at time `i` the level "length of the longest chain that ends at `i`". Two updates on the same level are at different vertices that are not adjacent, so they commute. If two updates at equal or adjacent vertices are given, the earlier one has the smaller level. So performing the updates level by level gives the same operator as `w`. There are fewer than `k` levels, and the vertices of one level are part of one sweep, in any order.

**Conclusion.** Let `ν` be the law after `k` sweeps from all plus, and `B` the set where its density is at least 1. `B` is increasing, and the distance of `ν` from `μ` is `ν(B) - μ(B)`. For each good `w` censoring gives `ν(B) <= ν_w(B)`, where `ν_w` is the law after the updates `w`. The mean of `ν_w(B)` over all `w` is the probability of `B` after `T` random updates. So

`ν(B) - μ(B) <= d^+(T) + Pr(w not good) <= d^+(T) + 1/16`,

where `d^+(T)` is the distance after `T` random updates from all plus (use `ν(B) <= 1` for the bad `w`). Take `T = t_mix^+(P; 1/8)`. The distance after `k` sweeps is at most `3/16 < 1/4`, and

`n k <= e^2 (Δ+1) T + n log(16 n) + n`.

By Ding and Peres (arXiv:0909.5162) `T >= c n log n` with an absolute `c > 0`, for `n >= 2`. So `n t_mix^+(P_α; 1/4) <= C (Δ+1) T`. QED

# What is used

- Levin, Peres and Wilmer, second edition, Theorem 7.4 (bottleneck bound).
- Y. Peres and P. Winkler, *Can extra updates delay mixing?*, arXiv:1112.0603, for the censoring inequality and the increasing density.
- J. Ding and Y. Peres, *Mixing time for the Ising model: a uniform lower bound for all graphs*, arXiv:0909.5162, for the start "all plus".
