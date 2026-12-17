---
rg: 2
id: convex-ring-shy-coupling-only-if-rotated-proof
kind: route
title: "Nobody can pass in a convex ring, so the difference of the harmonic angles is a bounded martingale, hence constant, and this forces a rotation"
target: convex-ring-has-a-shy-coupling-only-if-it-can-be-rotated
requires: []
---

Notation as in the claim: `D = Ω \ K`, both `Ω` and `K` convex with `C^{2,α}` boundary, `K` with interior points. `cl D` is the closure, `ν` the unit normal on `∂D` that points into `D`. Points of the plane are also complex numbers.

## 1. The coordinates

Let `g` be the harmonic function in `D` with `g = 0` on `∂K` and `g = L` on `∂Ω`. Choose the constant `L > 0` so that the conjugate function `h` grows by 1 on one round about `K`. Then `f = h + ig` is a conformal map from the universal cover of `D` onto the strip `{0 < Im w < L}`, and one round corresponds to `w -> w + 1`. By the theorem of Kellogg and Warschawski, `f` is `C^{2,α}` up to the boundary and `f' ≠ 0` there. So `(h,g)` in `R/Z × [0,L]` are coordinates on `cl D`, and with a constant `C_0`

(1.1) `|x - y| ≤ C_0 (|s| + |g(y) - g(x)|)` whenever `h(y) - h(x) = s` modulo 1.

The vector fields `∇h` and `∇g` are single-valued on `cl D`, orthogonal, and of the same length `|f'| =: e^ω`. Let `M` be the maximum of `|∇h|`. On `∂D`, `∇h` is tangential, so

(1.2) `∂_ν h = 0`; `∂_ν g = |∇g| > 0` on `∂K`; `∂_ν g = -|∇g| < 0` on `∂Ω`.

We write `ω(h,a)` for `ω` at the point with coordinates `h` and `g = a`.

**Lemma 1.** For every `h`, the function `a -> ω(h,a)` is strictly decreasing on `[0,L]`.

*Proof.* Let `χ` be the angle of `∇h`. Since `f' = h_x - i h_y`, we have `log f' = ω - iχ`. As a function of `w = h + ig` this is holomorphic and `C^1` up to the boundary, so the Cauchy-Riemann equations give `ω_g = χ_h`. This is a harmonic function in the strip, with period 1 in `h`.

On a wall, `h -> f^{-1}(h + ig)` runs along the wall in the direction of `∇h`, and `χ` is the angle of its tangent. The vector `∇g` is `∇h` turned by `+90°`. On `∂K` and on `∂Ω` it points away from `K` and out of `Ω`, respectively. So the outer normal of the convex set is on the left, and the wall is run through clockwise. The tangent of a convex curve that is run through clockwise turns to the right only. So `χ_h ≤ 0` on both walls, and not everywhere `= 0`, since the total turn is `-2π`. By the maximum principle `ω_g = χ_h < 0` for `0 < g < L`. ∎

## 2. The two motions

Let `X, Y` be co-adapted, with common filtration `(F_t)`. Then `dX = dB^X + ν(X) dL^X` and `dY = dB^Y + ν(Y) dL^Y`, where `B^X, B^Y` are Brownian motions for `(F_t)`, and `L^X, L^Y` are the local times at the wall. There is a progressive matrix process `J_t` with `|J_t| ≤ 1` (operator norm) and

(2.1) `d⟨a·B^X, b·B^Y⟩ = b·J_t a dt` for all vectors `a, b`.

Follow `h(X)` and `h(Y)` continuously, and put `H = h(Y) - h(X)`, `Γ = g(Y) - g(X)`. By Itô's formula and (1.2)

(2.2) `dH = ∇h(Y)·dB^Y - ∇h(X)·dB^X`,

(2.3) `dΓ = ∇g(Y)·dB^Y - ∇g(X)·dB^X + dR`, where `R` can increase only when `Y` is on `∂K` or `X` is on `∂Ω`.

In particular `R` does not increase while `Γ > 0`: then `g(Y) > 0` and `g(X) < L`.

**Lemma 2 (nobody can pass).** For every `ε > 0` there is `p > 0`, which depends only on `D` and `ε`, with the following property. If `τ` is a stopping time with `H_τ` in `Z` on `{τ < ∞}`, then on this event

`P(|X_t - Y_t| < ε for some t in [τ, τ+1] | F_τ) ≥ p`.

*Proof.* We may take `τ = 0` and argue conditionally on `F_0`. Change the lifts so that `H_0 = 0`. If `Γ_0 = 0`, then `X_0 = Y_0`. Exchange `X` and `Y` if necessary (this replaces `J` by its transpose), so that `Γ_0 > 0`.

*Constants.* Let `ζ = min(ε/(4C_0), L/2)`. By Lemma 1, `e^{2ω(h,a)} - e^{2ω(h,b)} > 0` for `b - a ≥ ζ`. By compactness there are `m > 0` and `0 < η ≤ ζ` with

(2.4) `|∇h(x)|^2 - |∇h(y)|^2 ≥ 2m` if `g(y) - g(x) ≥ ζ` and `|h(y) - h(x)| ≤ η`

(for suitable lifts). Let `A > 0` be large and `t_1 = 2LM/(Am)`.

*The direction.* Let `w_t = J_t^T ∇h(Y_t) - ∇h(X_t)`. Choose a progressive unit vector `α_t` with `α_t·w_t = 0` and `α_t·∇g(X_t) ≥ 0`. This is possible in the plane. Put `β_t = J_t α_t`, so `|β_t| ≤ 1`, and

(2.5) `c := ∇h(X)·α = ∇h(Y)·β`.

Write `P = |∇h(X)|` and `Q = |∇h(Y)|`. Since `∇h` and `∇g` are orthogonal and of equal length, and `|α| = 1`, `|β| ≤ 1`,

`∇g(X)·α = √(P^2 - c^2)` and `|∇g(Y)·β| ≤ √(Q^2 - c^2)`.

If `Γ ≥ ζ` and `|H| ≤ η`, then `P^2 - Q^2 ≥ 2m` by (2.4), so

(2.6) `∇g(Y)·β - ∇g(X)·α ≤ √(Q^2 - c^2) - √(P^2 - c^2) = -(P^2 - Q^2)/(√(Q^2 - c^2) + √(P^2 - c^2)) ≤ -m/M`.

*The drift.* Let `Z = exp(A∫_0^{t_1} α·dB^X - A^2 t_1/2)` and `dP' = Z dP`. By Girsanov's theorem and (2.1), under `P'` the processes `B^X - A∫α dt` and `B^Y - A∫β dt` are Brownian motions up to time `t_1`. By (2.5) the two drift terms in (2.2) cancel. So under `P'`

* `H` is a martingale with `d⟨H⟩ ≤ 4M^2 dt`;
* `Γ_t ≤ Γ_0 - (Am/M) t + N_t` up to the time `σ`, where `N` is a martingale with `N_0 = 0` and `d⟨N⟩ ≤ 4M^2 dt`, and `σ` is the first time with `Γ ≤ ζ` or `|H| ≥ η`. This follows from (2.3) and (2.6).

By Doob's inequality, `P'(sup |H| ≥ η or sup |N| ≥ L) ≤ 16 M^2 t_1 (η^{-2} + L^{-2})`, with suprema over `[0,t_1]`. Take `A` so large that this is at most `1/2` and `t_1 ≤ 1`. On the complementary event `σ ≤ t_1`, for otherwise `Γ_{t_1} < L - 2L + L = 0`, although `Γ > ζ` before `σ`. At time `σ` we then have `|H| < η ≤ ζ` and `0 < Γ ≤ ζ`, so `|X - Y| ≤ 2C_0 ζ < ε` by (1.1).

So the event `E` in the lemma has `P'(E) ≥ 1/2`. By the Cauchy-Schwarz inequality `1/4 ≤ P(E) E[Z^2] = P(E) e^{A^2 t_1}`. Take `p = e^{-A^2 t_1}/4`. ∎

## 3. From a shy pair to a stationary one

**Lemma 3.** If `D` has a co-adapted shy coupling with the constant `ε`, then it has a co-adapted pair `(X,Y)` that is stationary (as a pair) and satisfies `|X_t - Y_t| ≥ ε` for all `t` almost surely.

*Proof.* Let `𝒫` be the set of laws on `C([0,∞), cl D × cl D)` for which, for every `u` in `C^2(cl D)` with `∂_ν u = 0`, both `u(X_t) - (1/2)∫_0^t Δu(X_s) ds` and the same expression with `Y` are martingales for the filtration generated by `(X,Y)`. The martingale problem for these `u` is well-posed and describes reflected Brownian motion, since the Neumann resolvent maps `C^α` into `C^{2,α}`. So `𝒫` consists of the laws of the co-adapted pairs. It is closed under weak limits, mixtures, time shifts, and conditioning on events of `F_s` followed by the shift by `s`. It is tight, since each marginal is a reflected Brownian motion in a compact space.

Let `A = {|X_t - Y_t| ≥ ε for all t}`, a closed set of paths, and let `P(A) > 0`. By Lévy's theorem `P(A | F_n) -> 1_A`. So for each `n` there is a time `s_n` such that `G_n = {P(A | F_{s_n}) > 1 - 1/n}` has positive probability. Condition on `G_n` and shift by `s_n`. The result is in `𝒫` and gives `A` probability at least `1 - 1/n`. A weak limit `Λ` for `n -> ∞` has `Λ(A) = 1`, since `A` is closed. The means `(1/T)∫_0^T Λ∘θ_s^{-1} ds` over the time shifts `θ_s` are in `𝒫` and give `A` probability 1. Each weak limit for `T -> ∞` is stationary and has both properties. ∎

## 4. Proof of the theorem

**If there is a rotation.** Let `S(z) = z_0 + u(z - z_0)`, `|u| = 1`, `u ≠ 1`, with `S(D) = D`. `S` maps the hole `K` onto itself, so it fixes the centre of mass of `K`. So `z_0` is this point, and it is an interior point of `K`. Let `r > 0` be its distance from `D`. Then `Y = S(X)` is a reflected Brownian motion for the filtration of `X`, and `|X - Y| = |1-u| |X - z_0| ≥ |1-u| r`.

**If there is a shy coupling.** Take the stationary pair of Lemma 3.

*Step 1: `H` is constant.* If `H` had an integer value at some time with positive probability, Lemma 2 at the first such time would give `|X - Y| < ε` with positive probability. So almost surely `H` never is an integer, and we choose the lifts so that `0 < H < 1` for all times. Then `H_t` is the fractional part of `h(Y_t) - h(X_t)`, a function of the state `(X_t, Y_t)`. By (2.2) `H` is a bounded martingale, so `Σ_n E(H_{n+1} - H_n)^2 ≤ 1`. The increment `H_{n+1} - H_n` depends only on the paths of `X` and `Y` in `[n,n+1]`, and in the same way for each `n`. By stationarity all terms are equal, so they are 0. The same holds for each step length, so `H_t = c` for all `t`, where `c` in `(0,1)` is `F_0`-measurable.

*Step 2: equal lengths.* By (2.2) and (2.1) the bracket of `H` has the density `P^2 + Q^2 - 2∇h(Y)·J∇h(X) ≥ (P - Q)^2`, with `P = |∇h(X)|` and `Q = |∇h(Y)|`. So `P = Q` for almost all `t`, and by continuity for all `t`. If `X_t` has the coordinates `(h,a)`, then `Y_t` has the coordinates `(h+c, b)` with

(4.1) `ω(h+c, b) = ω(h, a)`.

*Step 3: `ω` has the period `c`.* Condition on `c`. Since `c` is `F_0`-measurable, `X` is still a reflected Brownian motion, and `X_1` has a positive density on `D`. So for almost all `(h,a)` there is `b` in `[0,L]` with (4.1), and by compactness there is one for all `(h,a)`.

Take `a = 0`. By Lemma 1, `ω(h,0) = ω(h+c,b) ≤ ω(h+c,0)`. Both sides have the same integral over a period in `h`, so `ω(h,0) = ω(h+c,0)` for all `h`. Take `a = L`. In the same way `ω(h,L) = ω(h+c,b) ≥ ω(h+c,L)`, so again there is equality for all `h`. The function `ω(h+c,a) - ω(h,a)` is harmonic in the strip, periodic in `h`, and zero on both boundary lines. So it is zero. By Lemma 1 the number `b` in (4.1) is unique, so `b = a`.

*Step 4: the rotation.* So `Y_t = S(X_t)`, where `S` is the map `(h,a) -> (h+c,a)` of `D` onto itself, that is `S = f^{-1}(f + c)`. It is holomorphic, and `|S'(z)| = e^{ω(z) - ω(S(z))} = 1` by Step 3. So `S'` is a constant `u` with `|u| = 1`, and `S` is a rigid motion. It is not the identity, since `0 < c < 1`, and not a translation, since `D` is bounded. So it is a rotation other than the identity, and `S(D) = D`. This proves the theorem and the addition. ∎

**Corollary.** A rotation that maps `B((0,0),3) \ B((1,0),1)` onto itself maps the outer circle and the inner circle onto themselves. So it fixes both centres, and it is the identity. By the theorem this domain has no co-adapted shy coupling.
