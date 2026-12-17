---
rg: 2
id: metropolis-relaxes-diffusively-on-polynomial-growth-proof
kind: route
title: "Inside a ball of radius p^(-1/2) the target is a mixture of uniform laws on balls; outside it the entropy potential is bounded"
target: metropolis-relaxes-diffusively-on-polynomial-growth
requires:
  - metropolis-relaxation-on-groups-is-entropy
---

Notation as in `metropolis-relaxation-on-groups-is-entropy-proof`, whose numbers (0.1) to (2.3) are used: `a = 1-p`, `q = p/a`, `R = 1/(aμ_*)`, `m(x,y) = min(π(x), π(y))`, `E` the Dirichlet form, `S(f) = Σ πf^2`. Let `|x|` be the word length for the support of `μ`, `B(z,r)` the balls, `ℓ = p^(-1/2)`. `c, C > 0` depend only on `(G, μ)` and may change from line to line.

**Reductions.** With `μ' = (δ_e + μ)/2` we have `τ'(p) = 2τ(2p/(1+p))` (section 3 there). So let `μ(e) >= 1/2`. For `p` in a compact part of `(0, 1/2]` the bound `4/(μ_* p^2)` is enough from above. For the lower bound there take `f = 1_e`. With `u = π(e)`, `Var(f) = u(1-u)` and `E(f) <= min(u, 1-u) <= 2u(1-u)`, so `τ(p) >= 1/2`. So let `p` be small.

## 0. Known facts

By Gromov and Bass, `|B(e,r)|` lies between two multiples of `r^D` for `r >= 1`, with an integer `D >= 1`.

- **(G)** `P^k(x,y) <= C k^(-D/2) exp(-c d(x,y)^2/k)` for `k >= 1`, and for each `A` there is `c_A > 0` with `P^k(x,y) >= c_A k^(-D/2)` if `d(x,y) <= A√k` and `k >= C_A`. So `E|X_k| <= C√k`.
- **(H)** If `u > 0` and `aPu = u` on `B(x, ℓ/2)`, then `u(x) <= C u(y)` for `d(x,y) <= cℓ`. This is the parabolic Harnack inequality for `w(k,y) = a^(-k) u(y)`. This function satisfies `w(k+1,·) = P w(k,·)` there, and `a^(-k)` is bounded for `k <= ℓ^2`.
- **(B)** `Σ_(x in B(e,r)) (f(x) - f_r)^2 <= C r^2 Σ_(x,y in B(e,3r)) P(x,y) (f(x)-f(y))^2`, where `f_r` is the mean over `B(e,r)`. Proof: write two points of the ball as `x` and `xg` with `|g| <= 2r`, join them by `x g_i`, where `g_i` runs along a fixed shortest word for `g`, use Cauchy–Schwarz, and sum over `x` for fixed `g` and `i`. The left side times `2|B(e,r)|` is at most `|B(e,2r)| (2r)^2/μ_*` times the sum on the right. Then use `|B(e,2r)| <= C|B(e,r)|`.

**Where (G) and (H) come from.** Both follow from the growth of the balls and (B), by a theorem of T. Delmotte, *Parabolic Harnack inequality and estimates of Markov chains on graphs*, Rev. Mat. Iberoamericana 15 (1999), 181–232: volume doubling together with the Poincaré inequality on balls is equivalent to the two-sided Gaussian bounds, and to the parabolic Harnack inequality. We use it as restated by M. Murugan and L. Saloff-Coste, [arXiv:1506.07539](https://arxiv.org/abs/1506.07539), Theorem 1.3, where the ball on the right side of (B) may be larger. The condition on the graph, a common positive lower bound for `P(x,x)` and for `P(x,y)` at neighbours, holds because `μ(e) >= 1/2` and `μ` has finite support. The lower Gaussian bound holds there for `d(x,y) <= c_3 k`, which covers `d(x,y) <= A√k` once `k >= (A/c_3)^2`. For groups such bounds are due to W. Hebisch and L. Saloff-Coste, *Gaussian estimates for Markov chains and random walks on groups*, Ann. Probab. 21 (1993). We have not opened the two older papers.

## 1. The size of π

**(1.1) Far away.** Let `A(z)` be the mean of `π` over `B(z,ℓ)`. If `d(z,z') <= 2ℓ`, then `π(z) >= cA(z')`: take `k = ⌈ℓ^2⌉` in `π >= a^k P^k π`, where `a^k >= 1/8`, and use the lower bound in (G) for the points of `B(z',ℓ)`, which are at distance at most `3ℓ` from `z`. Hence `A(z) >= cA(z')` for `d(z,z') <= ℓ`. If `|x| >= ℓ`, then `aPπ = π` on `B(x,ℓ/2)`, so `π(x) <= CA(x)` by (H). Follow a shortest path from `x` to `xg` in steps of length `ℓ`:

`log(π(x)/π(xg)) <= C(1 + |g|/ℓ)` for `|x| >= ℓ` and all `g`.

**(1.2) Near `e`.** Put `B_j = B(e, 2^j)`, `c_j = 2^(j(2-D))`. Fix `J` with `4ℓ <= 2^J < 8ℓ`, and let `ψ = Σ_(0<=j<=J+2) c_j 1_(B_j)`. Then `cpψ <= π <= Cpψ` on `B_(J+2)`. Indeed, sum (G) over the blocks `4^j <= k < 4^(j+1)`; a block has the size `2^(j(2-D))`. Let `r = |x|`. Blocks with `2^j < r` give together at most `C r^(2-D)`, because of the Gaussian factor. Blocks with `2^j > ℓ` give at most `Cℓ^(2-D)`, because of `a^k`. The lower bound uses the blocks with `r <= 2^j <= ℓ`, or the block at `ℓ` if there are none. For the finitely many `k < C_A` use `P^k(e,x) > 0` for `|x| <= k`, since `μ(e) >= 1/2`. The term `k = 0` matters only at `e` and is at most a constant times `ψ(e)`.

## 2. Poincaré inequality near `e`

**Claim.** For every `f` let `b` be its mean over `B_J`. Then `Σ_(x in B_J) π (f-b)^2 <= Cℓ^2 E(f)`.

Let `m_j` be the mean of `f` over `B_j`, `D_j = Σ_(x,y in B_j) P(x,y)(f(x)-f(y))^2`, and `δ_j = |m_j - m_(j+1)|`. On `B_J` the terms `c_(J+1)`, `c_(J+2)` change `ψ` only by a constant factor. So up to constants the left side is `p` times

`Σ_(j<=J) c_j Σ_(B_j) (f - m_J)^2 <= 2 Σ_(j<=J) c_j Σ_(B_j) (f - m_j)^2 + 2 Σ_(j<=J) c_j |B_j| (m_j - m_J)^2`.

*First sum.* By (B) it is at most `C Σ_j c_j 4^j D_(j+2)`.

*Second sum.* `c_j|B_j|` has size `4^j`. By Cauchy–Schwarz `(m_j - m_J)^2 <= 2 Σ_(j<=i<J) 2^(i-j) δ_i^2`. So the sum is at most `C Σ_i δ_i^2 2^i Σ_(j<=i) 2^j <= C Σ_(i<J) 4^i δ_i^2`. By (B) for `B_(i+1)`, `δ_i^2 <= |B_i|^(-1) Σ_(B_(i+1)) (f - m_(i+1))^2 <= C 2^(-iD) 4^i D_(i+3)`. So `4^i δ_i^2 <= C 4^i c_i D_(i+3)`, with `i + 3 <= J + 2`.

Shifting `j` by at most 3 changes `c_j` by a constant factor. So both sums are at most `C 4^J Σ_(j<=J+2) c_j D_j`. An edge counts in `D_j` if both ends are in `B_j`; so `Σ_j c_j D_j <= Σ_(x,y) P min(ψ(x),ψ(y)) (f(x)-f(y))^2`, where the sum is over `x, y in B_(J+2)`. With (1.2) this is at most `(C/p) E(f)`. As `4^J <= 64ℓ^2`, the claim follows.

## 3. The potential is bounded far away

Let `k = ⌈1/p⌉` and, as in section 1 of the main proof, `W = P(-log π) + log π + q >= 0`. Let `V = Σ_(i<k) P^i W` and `v = Σ_(i>=0) a^i P^i W`. By telescoping

`V(x) = E log(π(x)/π(xX_k)) + kq`, with `kq <= 3`.

**`|x| >= ℓ`.** By (1.1) and `E|X_k| <= Cℓ`: `V(x) <= C`.

**`|x| < ℓ`.** Take `x_0` with `|x_0| = ⌈ℓ⌉`. Then `d(x,x_0) <= 3ℓ`. The steps in (1.1) give `π(xg) >= c^(1+|g|/ℓ) A(x_0) >= c^(2+|g|/ℓ) π(x_0)`. So `V(x) <= C + log(π(x)/π(x_0))`, and by (1.2) `V(x) <= C (1 + log(ℓ/(1+|x|)))`, for `ℓ >= 1`.

**The sum.** `v <= Σ_(j>=0) a^(jk) P^(jk) V <= Σ_j e^(-j) P^(jk) V`. For `j >= 1`, `P^(jk)(x,y) <= Cℓ^(-D)`. So at every point

`P^(jk) V <= C + Cℓ^(-D) Σ_(|y|<ℓ) log(ℓ/(1+|y|)) <= C`,

since the points with `2^(-i-1)ℓ <= |y| < 2^(-i)ℓ` give at most `C (i+1) 2^(-iD)`. The term `j = 0` is `V(x)`, which is at most `C` for `|x| >= ℓ - 1`. So

**(3.1)** `v(x) <= N` for all `|x| >= ℓ - 1`, with a constant `N >= 9.6`.

## 4. Functions that vanish near `e`

**Claim.** If `g` is bounded and vanishes on `B(e,ℓ)`, then `S(g) <= (C/p) E(g)`.

This is section 2 of the main proof, with `g` for `f` and `N` for `M`. In (2.1), (2.2) and (2.3) there, a summand is not zero only if one end of the edge is in the support of `g`. Then both ends have length at least `ℓ - 1`, and `v <= N` there by (3.1). In `Σ π g^2 v W` and `Σ π g^2 v^2` only the support counts. The other steps, (0.4), (0.5), (1.3) and the closing with `R >= 1` and `N >= 9.6`, do not change. The result is `S(g) <= 6.4 N E(g)/(μ_* p)`.

## 5. The upper bound

Let `f` be bounded and subtract `b` from section 2, so that `Σ_(B_J) πf^2 <= Cℓ^2 E(f)`. Let `η(x) = min(1, max(0, |x|/ℓ - 1))` and `g = ηf`. Then `g` vanishes on `B(e,ℓ)`, and `g = f` outside `B(e,2ℓ)`, which lies in `B_J`. From `g(y) - g(x) = η(y)(f(y)-f(x)) + f(x)(η(y)-η(x))`, `|η(y)-η(x)| <= 1/ℓ`, and `m <= π(x)`:

`E(g) <= 2E(f) + ℓ^(-2) Σ_(|x| <= 2ℓ+1) π f^2 <= C E(f)`,

because `B(e,2ℓ+1)` lies in `B_J`. By section 4, `S(g) <= (C/p) E(f)`. So

`Var(f) <= Σ πf^2 <= Σ_(B_J) πf^2 + S(g) <= (C/p) E(f)`.

## 6. The lower bound

Use the test function `|x|`, stopped at a large value. It changes by at most 1 along an edge, so `E <= 1/2`, and `τ(p) >= 2 Var|X_T|`, where `P(T = k) = p a^k`. (This is Ferudun's inequality.) For small `ε`, with probability at least `c_ε > 0` we have `T <= ε^3 ℓ^2` and `|X_T| <= εℓ`, by `E|X_k| <= C√k` and Markov's inequality. By the lower bound in (G) there is a constant `c' > 0` such that `|X_T| >= c'ℓ` with probability at least `c'`: for `ℓ^2 <= k <= 2ℓ^2` the walk is in `B(e,ℓ)` but not in `B(e,c'ℓ)` with probability at least `c'`, if `c'` is small. Take `ε = c'/2`. So `Var|X_T| >= cℓ^2 = c/p`.
