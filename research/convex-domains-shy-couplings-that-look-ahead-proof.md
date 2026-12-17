---
rg: 2
id: convex-domains-shy-couplings-that-look-ahead-proof
kind: route
title: "Give both paths the same clock, show that every moving target is missed with probability at least 1/2, and match the paths with Strassen's theorem"
target: convex-domains-can-have-shy-couplings-that-look-ahead
requires: []
---

Notation as in the claim: `d ≥ 3`, `Q = (0,1)^d`. `C` and `c` are positive constants that depend only on `d` and may change from line to line.

## 1. Proof of (a)

**Folding.** Let `φ: R^d -> [0,1]^d` take each coordinate to its distance from the nearest even integer. `φ` does not increase distances, and it maps Brownian motion in `R^d` to reflected Brownian motion in `Q`.

**One clock for both.** Let `0 < ρ < 1/6`. Cut a Brownian motion in `R^d` at the successive exits from balls of radius `ρ` around the last cutting point. Let `σ_k` be the durations and `U_k` the displacements of the pieces. The pieces are independent and have the same law. By rotation invariance `U_k` is uniform on the sphere of radius `ρ` and independent of `σ_k`.

Now take one sequence `(σ_k)` for both motions. Take displacements `(U_k)` and `(V_k)` such that the pair `(U,V)` is independent of `(σ_k)`, and each of the sequences `U` and `V` alone is independent and uniform. How `U` and `V` depend on each other is free, and they may look ahead. Given durations and displacements, fill in the pieces of both motions independently from the conditional law of a piece. Then each of the two motions alone is a Brownian motion. Let `S_k` and `S'_k` be their positions at the cutting times. In a piece each moves by at most `ρ`. So

(1.1) if `|φ(S_k) - φ(S'_k)| ≥ 3ρ` for all `k`, then the folded motions satisfy `|X_t - Y_t| ≥ ρ` for all `t`.

**Hitting estimate.** Let `W` be a walk in `R^d`, from any start, with independent steps that are uniform on the sphere of radius `ρ`. For `3ρ ≤ s ≤ 1/2`, `z` in `[0,1]^d` and `k ≥ 1`,

(1.2) `P(|φ(W_k) - z| < s) ≤ C s^d (1 + (kρ^2)^(-d/2))`.

*Proof.* `φ` is defined on the torus `(R/2Z)^d`, and it is an isometry on each closed cell of side 1. So `{w : |φ(w) - z| < s}` lies in at most `2^d` balls of radius `s` in the torus, one for each cell. It is enough to bound the probability of one such ball, with centre `w_0`.

Let `h(t) = (sin(t/2)/(t/2))^2`. Its Fourier transform is bounded and vanishes outside `[-1,1]`. For `0 < θ ≤ 1` put `g(x) = Π_j Σ_n h(θ(x_j - w_0j + 2n)/s)`, with `n` in `Z`. Then `g ≥ c` on the ball. The Fourier coefficient of `g` at `m` in `Z^d` (frequency `πm`) has absolute value at most `C (s/θ)^d`, and it is zero unless `|π m_j| ≤ θ/s ≤ θ/(3ρ)` for all `j`.

Let `ψ` be the characteristic function of the uniform law on the unit sphere. There is `ξ_0 > 0` with `|ψ(ξ)| ≤ exp(-c|ξ|^2)` for `|ξ| ≤ ξ_0`. Fix `θ`, depending only on `d`, with `θ√d/3 ≤ ξ_0`. Then `|πρm| ≤ ξ_0` for all `m` that occur, and

`c P(W_k in the ball) ≤ E g(W_k) ≤ C s^d Σ_m exp(-c kρ^2 |m|^2) ≤ C s^d (1 + (kρ^2)^(-d/2))`. QED

**Every moving target is missed with probability at least 1/2.** Let `N` be the smallest integer with `Nρ^2 ≥ 1`. By (1.2) with `k = N` and `s = r`, `P(|φ(W_N) - z| < r) ≤ 2C r^d` for all `z`, if `3ρ ≤ r ≤ 1/2`. Fix `r`, depending only on `d`, such that this is at most `1/4`.

Let `s_0, s_1, ..., s_N` be any fixed sequence in `R^d` with `|s_k - s_(k-1)| = ρ` and `|φ(s_0) - φ(W_0)| ≥ r`. As long as `2kρ ≤ r - 3ρ`, the distance of `φ(W_k)` and `φ(s_k)` is at least `3ρ`. For the other `k` use (1.2) with `s = 3ρ`:

`P(|φ(W_k) - φ(s_k)| < 3ρ for some k ≤ N) ≤ C Σ_(k > (r-3ρ)/(2ρ)) k^(-d/2) + C (N+1) ρ^d`.

Since `d ≥ 3` and `r` is fixed, the right side tends to 0 as `ρ -> 0`. Fix `ρ`, depending only on `d`, such that it is at most `1/4`. Then

(1.3) `P(|φ(W_k) - φ(s_k)| ≥ 3ρ for all k ≤ N, and |φ(W_N) - φ(s_N)| ≥ r) ≥ 1/2`.

**At least half is enough.** Let `Ω` be the `N`-th power of the sphere of radius `ρ`, with the product `μ` of the uniform laws. For `a, b` in `R^d` with `|φ(a) - φ(b)| ≥ r` let `E` be the set of all `(u,v)` in `Ω × Ω` such that the walk from `a` with steps `u` and the walk from `b` with steps `v` satisfy the event in (1.3). `E` is closed. By (1.3), used once with the first walk fixed and once with the second walk fixed, all sections `E(u) = {v : (u,v) in E}` and `E^(-1)(v) = {u : (u,v) in E}` have measure at least `1/2`.

Let `A` be a closed nonempty subset of `Ω`, and let `E(A)` be the union of the `E(u)` with `u` in `A`. Then `μ(A) ≤ μ(E(A))`:

* if `μ(A) ≤ 1/2`, this holds since `E(A)` contains a section;
* if `μ(A) > 1/2`, then for each `v` the set `E^(-1)(v)` meets `A`, so `E(A) = Ω`.

By Strassen's theorem (V. Strassen, Annals of Mathematical Statistics 36 (1965), 423-439) there is a probability measure `π_(a,b)` on `E` with both marginals equal to `μ`. The set of `(a,b,u,v)` with `(u,v)` in `E_(a,b)` is closed, so the set of admissible measures is compact and has a closed graph in `(a,b)`. By the selection theorem of Kuratowski and Ryll-Nardzewski `π_(a,b)` can be chosen measurably in `(a,b)`.

**Gluing.** Start at `x` and `y`. When the first `j` blocks of `N` steps are chosen and the positions are `a` and `b`, draw the next block of `(U,V)` from `π_(a,b)`. By (1.3) the new positions, folded, are again at least `r` apart, so this can go on for ever. Given the whole past, the next block of `U` has law `μ`, whatever `a` and `b` are. So the sequence `U` is independent and uniform; the same holds for `V`. The folded positions are never closer than `3ρ` at a cutting time, and (1.1) gives (a) with `ε = ρ`. QED

## 2. Proof of (b)

This is also a case of Theorem 2 in `shy-couplings-need-not-be-rigid`, which is due to Peter Master. For the cube there is a short direct proof.

Let `m` be Lebesgue measure on `Q`, `P_s` the semigroup of reflected Brownian motion, and `(g,h) = ∫ g h dm`. As `t -> ∞`, the laws of `X'_t` and of `Y'_t = f(X'_t)` tend to `m` in total variation. So `f` preserves `m`, and `Tg = g ∘ f` is an isometry of `L^2(m)`. Compute the limit of `E[g(Y'_t) g(Y'_(t+s))]` for bounded `g` in two ways, with the Markov property of `Y'` and with that of `X'`, each in its own filtration:

(2.1) `(Tg, P_s Tg) = (g, P_s g)` for all `s > 0`.

Take `g(x) = cos(πx_i)`. This is an eigenfunction for the smallest nonzero eigenvalue, and the eigenspace is spanned by `cos(πx_1), ..., cos(πx_d)`. The right side of (2.1) is one exponential function of `s`. By uniqueness of Laplace transforms the spectral measure of `Tg` sits in one point, so `Tg` lies in the same eigenspace:

`cos(πf_i(x)) = Σ_j c_ij cos(πx_j)` for almost every `x`,

and the matrix `(c_ij)` is orthogonal, since `T` is an isometry. The supremum of the right side over the cube is `Σ_j |c_ij|`, so this is at most 1, while `Σ_j c_ij^2 = 1`. Hence each row has exactly one nonzero entry, and it is `1` or `-1`. So `f_i(x)` is `x_j` or `1 - x_j`, with different `j` for different `i`, and `f` agrees almost everywhere with a symmetry of the cube. This symmetry fixes the centre `c`.

`X'` visits each ball around `c` during a set of times of positive length, and for almost every `t` it is outside the exceptional null set. At such times in the ball `|X'_t - Y'_t| ≤ 2|X'_t - c|`. So the infimum is 0. QED
