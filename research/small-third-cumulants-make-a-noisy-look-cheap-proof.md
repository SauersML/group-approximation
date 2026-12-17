---
rg: 2
id: small-third-cumulants-make-a-noisy-look-cheap-proof
kind: route
title: "Follow the trace of a high power of the covariance matrix: its drift pulls it down to 1/t from any height, and small third cumulants keep the noise too weak to push it up again"
target: small-third-cumulants-make-a-noisy-look-cheap
requires: []
---

**What we are least sure of.** The halving step in section 4 is tight: it needs `1.7001 > 1.6931`. The constants of sections 2 and 3 enter there.

**The idea.** If nothing were random, the covariance matrix `C` would satisfy `C' = -C²`, and then `C ≤ 1/t` from every start. The random part of its motion consists of third cumulants. If they are small, it can raise the size of `C` by a constant factor only with a tiny probability, and the drift has pulled it down again before `t` has doubled.

The method is that of R. Eldan (https://arxiv.org/abs/1203.0893, proof of Proposition 3.1). Notation as on the claim page. All norms are operator norms, and `A = 201`.

## 1. The equations

As `|σ|² = n` is constant, the law `μ_t` of `σ` given `(y_s)_(s ≤ t)` has a density proportional to `exp(⟨y_t, σ⟩)` with respect to `μ`. It depends on `y_t` only. Put `m_t = E[σ | y_t]` and `W_t = y_t - ∫_0^t m_s ds`. This is a Brownian motion for the filtration of `y`, and by Itô's formula, for every function `f`,

(1.1) `d μ_t(f) = Σ_x Cov_t(f, σ_x) dW_x`.

With `f = σ_a σ_b`, `σ_a`, `σ_b` this gives

(1.2) `dC = -C² dt + Σ_x K_x dW_x`.

Put `D = C + 1/t`, short for `C + (1/t)I`. As `C` commutes with `I`, `C² + t^(-2) ≥ D²/2`. So

(1.3) `dD = -G dt + Σ_x K_x dW_x` with `G ≥ D²/2`,

and the assumption reads `‖Σ_x K_x²‖ ≤ ε²‖D‖³`. If it fails for the first time at some `t`, we stop there; this costs the probability `κ_0`.

## 2. The size of D

Let `Φ = tr D^p` and `Λ = Φ^(1/p)`. As `log n ≤ p`, we have `n^(1/p) ≤ e` and

(2.1) `‖C‖ ≤ ‖D‖ ≤ Λ ≤ e‖D‖`, `tr D^(p-1) ≤ eΛ^(p-1)`, `tr D^(p-2) ≤ e²Λ^(p-2)`, `tr D^(p+1) ≥ Λ^(p+1)/e`.

The last three are Hölder's inequality for the eigenvalues. By Itô's formula

`dΦ = p tr(D^(p-1) dD) + (p/2) Σ_(a+b=p-2) Σ_x tr(D^a K_x D^b K_x) dt`.

*Drift.* `tr(D^(p-1) G) ≥ tr(D^(p+1))/2 ≥ Λ^(p+1)/(2e)`.

*Second-order term.* In a basis of eigenvectors of `D` with eigenvalues `l_i`, `tr(D^a K D^b K) = Σ_(i,j) l_i^a l_j^b K_ij²`. The matrix `K` is symmetric and `l_i^a l_j^b + l_j^a l_i^b ≤ l_i^(p-2) + l_j^(p-2)` for `a+b = p-2`. So this trace is at most `tr(D^(p-2) K²)`. There are `p-1` pairs `(a,b)`. The term is at most

`(p(p-1)/2) tr(D^(p-2) Σ_x K_x²) ≤ (p²/2) ε² Λ³ e² Λ^(p-2)`.

Pass to `log Λ = (1/p) log Φ`. The second derivative of the logarithm adds a term `≤ 0`, which we drop. So

`d log Λ ≤ (-Λ/(2e) + (p/2) e² ε² Λ) dt + dN ≤ -Λ/(4e) dt + dN`,

because `ε² ≤ 1/(2e³p)`. Here `N` is the martingale with `dN = Σ_x tr(D^(p-1) K_x)/Φ dW_x`.

## 3. The random part

By Cauchy-Schwarz `tr(D^(p-1) K_x)² ≤ tr(D^(p-1)) tr(D^(p-1) K_x²)`. Summing over `x`,

`d⟨N⟩ ≤ (tr D^(p-1))² ε² Λ³ Φ^(-2) dt ≤ e² ε² Λ dt`.

Put `dI = Λ/(4e) dt`. Then `d⟨N⟩ ≤ 4e³ε² dI ≤ η² dI` with `η² = 81ε²`. For `X = N - I/2` we have

(3.1) `d log Λ ≤ dX - dI/2`,

and `exp(X/η²)` is a positive supermartingale, since its drift has the sign of `d⟨N⟩/(2η⁴) - dI/(2η²) ≤ 0`. So after any stopping time

(3.2) `X` ever rises by more than 1 with probability at most `exp(-1/η²)`.

## 4. From s to 2s

**Claim.** Let `1/n ≤ s` and `2s ≤ t_1`, and suppose `Λ ≤ A/s` at time `s`. Then `Λ ≤ A/(2s)` at time `2s`, except with probability `2 exp(-1/η²)`.

*Proof.* Let `τ` be the first time in `[s, 2s]` with `Λ ≤ A/(2es)`.

- If there is such a `τ`: except for one event (3.2), `log Λ` rises by at most 1 between `τ` and `2s`, by (3.1). So `Λ ≤ A/(2s)` at time `2s`.
- If there is none: `Λ > A/(2es)` on all of `[s, 2s]`, so `I` grows there by at least `s · A/(2es) · 1/(4e) = A/(8e²)`. Except for one event (3.2), `log Λ ≤ log(A/s) + 1 - A/(16e²)` at time `2s`. As `A/(16e²) ≥ 1.7001 > 1 + log 2`, this is below `log(A/(2s))`. ∎

## 5. The first line of the theorem

Let `A/n ≤ t ≤ t_1`. Halve `t` until for the first time `s ≤ 70/n`. Then `s > 35/n`, and at this time `sΛ ≤ es(n + 1/s) = e(sn+1) ≤ 71e < 193.1 < A`, because `‖C‖ ≤ n` always. The number of halvings is at most `log_2(2n)`, since `t ≤ 1`. By the claim `‖C_t‖ ≤ Λ ≤ A/t` except with probability `2 log_2(2n) exp(-1/η²) + κ_0 = κ`. ∎

## 6. The second line of the theorem

Let `v(t) = E Var(f(σ) | y_t)` with `0 ≤ f ≤ 1`. By (1.1) and Cauchy-Schwarz

`-v'(t) = E Σ_x Cov_t(f, σ_x)² ≤ E[‖C_t‖ Var_t(f)]`,

because the vector `c = (Cov_t(f, σ_x))_x` satisfies `|c|² = Cov_t(f, ⟨c,σ⟩) ≤ Var_t(f)^(1/2) ⟨c, C_t c⟩^(1/2)`.

If `t_1 ≤ A/n`, use `‖C_t‖ ≤ n`: then `v(t_1) ≥ e^(-A) Var(f)`. For `n ≥ 3` this is at least `n^(-A) Var(f)`. For `n = 2` use `t_1 ≤ 1`: `v(t_1) ≥ e^(-2) Var(f)`.

If `t_1 > A/n`, do the same up to `A/n`. After that `‖C_t‖ ≤ A/t` except with probability `κ`, and in this case `‖C_t‖ Var_t(f) ≤ n/4`. So `-v' ≤ (A/t) v + nκ/4`, and

`v(t_1) ≥ e^(-A) (A/(n t_1))^A Var(f) - nκ/4 ≥ n^(-A) Var(f) - nκ`. ∎

## 7. Two remarks of the claim page

*Two phases.* Let `σ = s(1,...,1)` with `s = ±1`, each with probability 1/2, and let `a = E[s | y]`. Then `‖C‖ = n(1-a²)`, `K_x` is `-2a(1-a²)` times the matrix with all entries 1, and `‖Σ_x K_x²‖ = 4a²(1-a²)² n³`. At `t = θ/n` the assumption reads `4a²(1-a²)² ≤ ε²(1-a² + 1/θ)³`, without `n`.

*Log-concave laws.* Let `μ` have covariance matrix `C > 0` and let `ν` be the law of `C^(-1/2)σ`, with third cumulants `H_y`. Then `K_x = Σ_y (C^(1/2))_xy C^(1/2) H_y C^(1/2)`, so `Σ_x K_x² = Σ_(y,z) C_yz C^(1/2) H_y C H_z C^(1/2) ≤ ‖C‖³ ‖Σ_y H_y²‖`. By the quoted Lemma 6.1 the last norm is at most 8 if `ν` is log-concave. The law given `y_t` is then log-concave too.
