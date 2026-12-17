---
rg: 2
id: soft-periodic-killing-gives-clouds-a-speed-residue-proof
kind: route
target: soft-periodic-killing-gives-particle-clouds-a-speed
requires: []
title: "Second proof of the theorem of Lin and Lu that a periodic killing rate can move a cloud of three or more particles: the third-order coefficient has a pole"
---

**Credit.** The statement proved here is due to Y. Lin and T. Lu, [arXiv:2610.18802](https://arxiv.org/abs/2610.18802). It is contained in their Theorem 3.3 and Corollary 3.5, up to a standard coupling step: the theorem gives the stationary speed `c_N β³ + O(β⁴)` with an explicit `c_N > 0` for every `N ≥ 3`, and the corollary gives the almost sure limit for the centre of mass under the stationary law. Section 1 is close to their Lemma 3.1 and Corollary 3.5. The recursion (1), (2) and the expansion with its function `G` follow their Section 3. What is new here is only Section 5: a pole and its residue in place of their computation of the coefficient. This page does not use their results. AI agents wrote this text, and no human expert has read it.

**Statement.** Let `N ≥ 3` and `ϑ > 1`. There is a smooth periodic `k > 0` on the line with `max k ≤ ϑ min k` such that `N` particles which move as independent standard Brownian motions, die at rate `k(place)` and are reborn at the place of a uniformly chosen other particle have a speed `V(k) ≠ 0`: from every start, `X_i(t)/t → V(k)` almost surely, for every `i`.

## 0. Notation

`λ = (N-1)/2` and `y = 1/(N-1)`, so `0 < y ≤ 1/2`. `x̄` is the mean of the `x_i`, and `diam(x) = max |x_i - x_j|`. `C_ij x` is `x` with `x_i` replaced by `x_j`.

    L₀ f  = ½ Laplace f + ½ sum_{i≠j} [f(C_ij x) - f(x)]
    A_φ f = y sum_{i≠j} φ(x_i) [f(C_ij x) - f(x)]

`L₀ + A_φ` is the generator for the rate `k = λ + φ`. `A_l` means `A_φ` with `φ(x) = e^{ilx}`.

Fix rational `u, v > 0` and put `l₁ = u`, `l₂ = v`, `l₃ = w = -(u+v)`. The rates are

    k(x) = λ + sum_{j=1,2,3} ε_j cos(l_j x + α_j),    |ε₁| + |ε₂| + |ε₃| ≤ λ/2,

so `λ/2 ≤ k ≤ 3λ/2`. Take `g > 0` with `u, v` in `gZ`, and let `p = 2π/g`, a period of `k`. `S` is the shift of all particles by `p`. A function of the configuration is *hidden* if it is invariant under `S`. The hidden process is the configuration modulo `S`.

## 1. Ergodicity and speed

*Construction.* Each particle has candidate deaths at rate `3λ/2`, each with a uniform donor and a uniform mark in `[0,1]`. A candidate is accepted when its mark is below `k(place)/(3λ/2)`, so surely when the mark is at most `1/3`. Clocks, donors, marks and the Brownian motions `W_i` are independent. Let `Γ` be the event that in `[0,1]` there are exactly `N-1` candidates, that they hit the particles `1, ..., N-1` in this order, all with donor `N` and mark at most `1/3`, and that there is none in `[1,2]`. Its probability is positive and depends on `N` only, and `Γ` is independent of the `W_i`.

*Minorization.* Given `Γ` and its times, `X(2)` is Gaussian. All means are `X_N(0)`, and the covariance matrix is at least `I` (from the noise in `[1,2]`) and at most `2N I`. So its density is at least some `c > 0` at all points with `|z_i - X_N(0)| ≤ 2p` for all `i`. Hence, modulo `S`, the law of `X(2)` is at least `b` times the image of the uniform law on `[0,p]^N`, with one `b > 0` for every start and all `ε`.

*Moments.* Let `J` be the number of candidates in `[0,2]` and `U = max_i sup_{t≤2} |W_i(t)|`. Follow the ancestral line of particle `i` back from time 2 to time 0, where it is at particle `a(i)`. It consists of at most `J+1` pieces of Brownian paths, so `|X_i(2) - X_{a(i)}(0)| ≤ 2(J+1)U`. On `Γ` all `a(i)` are `N`. So `diam X(2) ≤ 1_{not Γ} diam X(0) + 4(J+1)U`. With `(a+c)² ≤ (1+δ)a² + (1+1/δ)c²` and `δ` small,

    E (diam X(2))² ≤ r (diam X(0))² + C,    r < 1,  uniformly in ε.

So the hidden process has exactly one invariant law `ν_ε`, `sup_ε ν_ε(diam²) < ∞`, and `E_x f(X(t)) → ν_ε(f)` for every start and every hidden `f` with `|f| ≤ C(1+diam)`. By the minorization, two copies with different starts can be coupled so that their hidden states agree from a finite random time on.

*Speed.* The drift of `x̄` is `j = y sum_i k(x_i)(x̄ - x_i)`. It is hidden, and `|j| ≤ C diam`. Put `V = ν_ε(j)`. Under `ν_ε`, `x̄(t) - x̄(0)` is the integral of `j` plus a martingale whose increments over unit times are orthogonal with bounded second moments. The ergodic theorem and Kolmogorov's criterion give `x̄(t)/t → V` almost surely. Also `diam X(t)/t → 0` almost surely: at integers because the sum over `n` of `P(diam > cn)` is finite for every `c > 0`, and between integers in the same way with the maximum over `[n, n+1]`. So `X_i(t)/t → V` for every `i`, and by the coupling this holds from every start. Moreover

    t V = E_ν [x̄(t) - x̄(0)].

## 2. The functions

For a list `K = (k₁, ..., k_n)` of numbers, `n ≤ N`, let `E(K)(x)` be the mean of `exp(i sum_a k_a x_{i_a})` over all ordered `n`-tuples of distinct labels. The order in the list does not matter, zeros may be deleted, and the empty list gives 1. Put `d(K) = ½ sum k_a² + n(n-1)/2`. Direct counting gives

**(1)** `L₀ E(K) = -d(K) E(K) + sum over pairs {a,c} of E(K with k_a, k_c replaced by the one entry k_a + k_c)`,

**(2)** `A_l E(K) = sum_a { y sum_{c≠a} E(K; k_a → l, k_c → k_c + k_a) + (1-(n-1)y) E(K; k_a → l, and k_a appended) - E(K; k_a → k_a + l) }`.

For (1): when the particle in slot `a` copies one outside the tuple this gives `(N-n)E(K)`, against the loss `(N-1)E(K)`. That leaves `-(n-1)E(K)` for each `a`, times `½`. In (2) the factor of the middle term is `(N-n)/(N-1)`, so lists longer than `N` never occur.

Let `E'(K|k)` be `-i` times the derivative of `E(K, k+q)` in `q` at `q = 0`. For the empty list and `k = 0` this is `x̄`. Let `𝓔` be the span of all `E(K)` and `E'(K|k)` with entries in `gZ`, and `𝓔₀` the set of hidden functions in `𝓔`.

**(a) Growth.** For `f` in `𝓔₀`, `f` and its first and second derivatives are at most `C(1+diam)`. Proof: write the factor `x_i` in each `E'` as `(x_i - x₁) + x₁`. Then `f = B + x₁B₁`, where `B` is hidden and bounded by `C(1+diam)`, together with its derivatives, and `B₁` is a combination of `E(K)`, so hidden. As `f` is hidden, `0 = f(Sx) - f(x) = p B₁`.

**(b) Solving.** For `f` in `𝓔₀` there are `h` in `𝓔₀` and a number `m` with `L₀h = m - f`. Here `m = ν₀(f)`, and `h` is unique up to a constant.

Proof. Differentiating (1) gives `L₀E'(K|k) = -d E'(K|k) + ik E(K,k) + (E' of the merged lists)`, with `d = d(K,k)`. All `d` are positive except for the functions `1` and `x̄`. By induction on `n` there are `h` in `𝓔` and `m, m'` with `L₀h = m + m'x̄ - f`. Now `g₀(x) = h(Sx) - h(x)` is a combination of `E(K)`, so it is bounded and hidden, and `L₀g₀ = m'p`. A bounded function has no constant drift other than 0, so `m' = 0`. Then `g₀(x) = E_x g₀(X(t)) → ν₀(g₀)`, so `g₀` is a constant `c`. Replace `h` by `h - (c/p)x̄`, which is hidden; `L₀x̄ = 0`. Integrating against `ν₀` gives `m`. If `L₀h = 0` with `h` in `𝓔₀`, then `h(x) = E_x h(X(t)) → ν₀(h)`, so `h` is constant. Dynkin's formula holds here by (a) and the moments.

**(c)** `A_l` with `l` in `gZ` maps `𝓔₀` and `x̄` into `𝓔₀`, and `A_l 1 = 0`.

## 3. The expansion

Write `φ_j = cos(l_j x + α_j)`. For the empty word put `h = x̄`. For words of length 1, 2, 3 in the letters 1, 2, 3 let `h_{ωj}` in `𝓔₀` and `m_{ωj}` solve `L₀h_{ωj} = m_{ωj} - A_{φ_j}h_ω`. The `m_ω` do not depend on the choice of the constants, since `A_φ 1 = 0`. Let `ε_ω` be the product of the `ε_j` over the word, and `G = sum_{|ω|≤3} ε_ω h_ω`. All terms cancel except the constants and the words of length 3 followed by one more letter:

    (L₀ + sum_j ε_j A_{φ_j}) G = sum_{1≤|ω|≤3} ε_ω m_ω + O(|ε|⁴ (1+diam)).

`G - x̄` is hidden and at most `C(1+diam)`. So `tV = E_ν[G(X(t)) - G(X(0))]`. By Dynkin's formula and the uniform bound for `ν_ε(diam)`,

**(3)** `V(ε) = sum_{1≤|ω|≤3} ε_ω m_ω + O(|ε|⁴)`.

Two polynomials of degree at most 3 that differ by `O(|ε|⁴)` are equal. So the function `V(ε)` determines the polynomial in (3) and all its coefficients. Let `M(α)` be the coefficient of `ε₁ε₂ε₃`. It is the sum of `m_ω` over the six orders of 1, 2, 3. Splitting the cosines, `M(α)` is a sum over signs `τ = (τ₁,τ₂,τ₃)` of terms `M_τ exp(i τ·α)`. A shift of the line by `t` changes `α_j` into `α_j + t l_j` and leaves the speed unchanged, for every `ε`. So it leaves `M` unchanged, and `M_τ = M_τ exp(i t τ·l)` for all `t`. Hence `M_τ = 0` unless `τ·l = 0`. As `l₁ + l₂ + l₃ = 0` and no `l_j` is 0, only `τ = (1,1,1)` and `τ = (-1,-1,-1)` are left. And

**(4)** `8 M_(1,1,1) = sum over the six orders (a,b,c) of (u,v,w) of m(a,b,c)`,

where `m(a,b,c)` is made with `A_a`, `A_b`, `A_c` in place of the `A_φ`.

**If (4) is not 0 for some rational `u, v > 0`, the statement follows.** For then `M(α) ≠ 0` for some `α`, so the polynomial in (3) is not 0. On a ray on which its lowest nonzero homogeneous part is not 0 we have `V(ε) ≠ 0` for all small `ε`, and `max k / min k → 1` as `ε → 0`.

## 4. The number m(a,b,c) as a rational function

From here on every list has exactly one entry that contains `q`. For such a list let `d_q(K) = d(K) - q²/2`. For all `q` near 0 let `F₀ = E(q)` and

    (-q²/2 - L₀) F₁ = A_a F₀,   (-q²/2 - L₀) F₂ = A_b F₁,   (-q²/2 - L₀) F₃ = A_c F₂ - R(q) E(q).

These are solved by (1), from the longest lists down: divide the coefficient of a list by `d_q`, and add the result to the coefficient of each merged list. The list `(q)` has `d_q = 0`. In the third step its coefficient is `R(q)`. In the first two steps it does not occur, because (1) keeps the sum of the entries, `A_l` adds `l` to it, and `a` and `a+b` are not 0.

**Claim:** `m(a,b,c) = -i R'(0)`. At `q = 0` we have `F₀ = 1`, so `L₀F₁ = 0`. `F₁` is bounded and hidden, so constant. A shift of all particles by `t` multiplies it by `e^{iat}`, so `F₁ = 0` at `q = 0`. In the same way `F₂ = 0` at `q = 0`. Hence `h₁ = -i ∂_q F₁` and `h₂ = -i ∂_q F₂`, taken at `q = 0`, are hidden, and `L₀h₁ = -A_a x̄`, `L₀h₂ = -A_b h₁`. At `q = 0` the third equation says `L₀F₃ = R(0)`, so `R(0) = 0` and `F₃` is a constant `c'`. Its derivative says `L₀h₃ = -iR'(0) - A_c h₂` for `h₃ = -i ∂_q F₃`, and `h₃ - c'x̄` is hidden. So `-iR'(0) = ν₀(A_c h₂) = m(a,b,c)`.

For a list `K` with sum of entries `q` let `T(K)` be the coefficient that `E(K)` gives to `E(q)`:

**(5)** `T(q) = 1`, and `T(K) = (1/d_q(K)) sum over pairs of T(merged list)`.

`R(q)` is the sum of the coefficients of `A_c F₂` times `T`. So the sum of `R'(0)` over the six orders, call it `W(u,v)`, is a rational function of `u` and `v`. It is defined whenever `u`, `v`, `u+v` are real and not 0. It is enough to show that `W` is not the zero function, because then it is not 0 at some rational `u, v > 0`.

## 5. W has a pole on the curve u² + v² = -6

Let `Δ = (u²+v²)/2 + 3`. In the orders `(u,v,w)` and `(v,u,w)`, `F₁` contains `E(u,q)/(u²/2+1)` and `E(v,q)/(v²/2+1)`. By (2), `A_v` and `A_u` make from them the list `(u,v,q)`, with the coefficient

    k₀ = 2(1-y) [ 1/(u²/2+1) + 1/(v²/2+1) ],

and `d_q(u,v,q) = Δ`.

**No other denominator is divisible by Δ.** Every denominator is `d(K)` at `q = 0`, or a power of it, and `d(K)` has degree at most 2. If it is a multiple of `Δ`, then `sum k_a² = (n(n-1)/6)(u²+v²)`. For `n = 1` that is impossible. For `n = 2` as well: the entries have integer coefficients, and `1/3` is not a sum of two squares of integers. For `n = 4` the only list is `(u,v,w,q)`, with sum of squares `u²+v²+(u+v)²`. For `n = 3` the lists at `q = 0` are, up to order, `(a,b,0)` with `{a,b}` two of `u, v, w`; `(a,-a,0)` with `a` one of `u, v, w`; and `(u,v,w)`. The sum of squares is `u²+v²` only for `(u,v,q)`, which occurs only in the second step of the two orders above.

So `W = k₀ρ/Δ + (a rational function whose denominator is not divisible by Δ)`. Here `ρ` is the derivative at `q = 0` of the sum "coefficient times `T`" for `A_wΦ`, and `Φ` is `E(u,v,q)` together with the lists that it gives by merging:

    Φ = E(u,v,q) + a₀ E(s,q) + b_v E(u,v+q) + b_u E(v,u+q) + e E(s+q),      s = u+v.

`Δ` is irreducible. On the curve `Δ = 0` we have `(u²/2+1) + (v²/2+1) = -1`, so `k₀ = -2(1-y)/((u²/2+1)(v²/2+1))` is not 0. **It remains to show that `ρ` is not 0 everywhere on the curve.**

*The curve.* For each `s` there are points on it: `u` and `v` are the roots of `X² - sX + (s²+6)/2`. Let `s → +∞`. Then `u` and `v` are `s(1 ± i)/2 + O(1/s)`. So `u, v, w` and their squares have the exact orders `s` and `s²`. Put `σ = s²/2` and `Q = (u²+1)(v²+1) = (σ+3)² - 5`. All `O` below are for `s → ∞`.

*Coefficients.*
- `a₀ = 1/(σ+1)`.
- `d_q(u,v+q) = Δ - 2 + vq = -2 + vq`, so `b_v = -½ - vq/4 + O(q²)`. In the same way `b_u = -½ - uq/4 + O(q²)`.
- `d_q(s+q) = σ + sq`, so `e = (a₀ + b_v + b_u)/(σ+sq) = (a₀ - 1 - sq/4 + O(q²))/(σ+sq)`. At `q = 0` this is `-a₀`. Its derivative is `e' = s(a₀ - ¼)/σ = -1/(2s) + O(s⁻³)`.

*Values of T.*
- Lists of two: `T(k, q-k) = 1/(k² - kq + 1)`. For `k = ±u, ±v, ±s` the value is `O(s⁻²)` and the derivative `O(s⁻³)`.
- `(-a,a,q)` for `a = u, v, s`: `T` is even in `q` (change all signs), so the derivative is 0. The value is only `O(s⁻²)`, because merging `-a` and `a` gives `(q)` with `T = 1`; it is not used.
- `(u,v,q-s)`, `(w,u,v+q)`, `(w,v,u+q)`: here `(u²+v²)/2 = -3` gives `d_q = σ - sq`, `σ + vq`, `σ + uq`. Each merged list is one of the lists of two above. So the value is `O(s⁻⁴)` and the derivative `O(s⁻⁵)`.
- `(w,u,v,q)`: `d_q = σ + 3`, and all merged lists are lists of three from above. So the derivative is `O(s⁻⁷)`.

*The parts of Φ.* By (2):
1. `E(u,v,q)` gives `3(1-2y)` times `(w,u,v,q)`, `2y` times `(w,s,q)`, `(w,u,v+q)`, `(w,v,u+q)`, and `-1` times `(-v,v,q)`, `(u,-u,q)`, `(u,v,q-s)`. The derivative is `O(s⁻⁵)`.
2. `a₀E(s,q)` gives `a₀` times `2y(w,s+q) + 2(1-y)(w,s,q) - (q) - (s,q-s)`. The derivative of `T(q) = 1` is 0, and `a₀ = O(s⁻²)`. The derivative is `O(s⁻⁵)`.
3. `b_vE(u,v+q) + b_uE(v,u+q)`: `A_wE(u,v+q) = 2yE(w,s+q) + 2(1-y)E(w,u,v+q) - E(-v,v+q) - E(u,q-u)`, and the same with `u` and `v` exchanged. The derivatives of `T` are `O(s⁻³)`, times `-½`. The derivatives `-v/4` and `-u/4` of `b_v` and `b_u` go with the value `2y/(s²+1) + O(s⁻⁴) - [1/(u²+1) + 1/(v²+1)]`, which is the same for both. The bracket is `(u²+v²+2)/Q = -4/Q = O(s⁻⁴)`. Together this is `-(s/4)·2y/(s²+1) + O(s⁻³) = -y/(2s) + O(s⁻³)`.
4. `eE(s+q)`: `A_wE(s+q) = E(w,s+q) - E(q)`. With `e = -a₀` at `q = 0` this gives `-a₀·O(s⁻³) + e'(1/(s²+1) - 1) = 1/(2s) + O(s⁻³)`.

The sum is

    ρ = (1-y)/(2s) + O(s⁻³).

As `y ≤ ½`, `ρ` is not 0 for large `s`. So `W` has a pole along `Δ = 0` and is not the zero function. This proves the statement for every `N ≥ 3`. ∎

*Two particles.* For `N = 2` we have `y = 1` and `k₀ = 0`: the pole is absent. That is as it must be, since for two particles the speed is always 0 (proof on the page of the statement).

## 6. Checks by computer (not part of the proof)

In exact rational arithmetic: (A) For `(u,v,w) = (1,1,-2)` the recursion of section 4 gives `W = 8c_N`, with the `c_N` printed by Lin and Lu, for `N = 2, ..., 7`. (B) Close to the curve, `ΔW` agrees with `k₀ρ`, where `ρ` is computed from the full formula by hand, at three points for each of `N = 3, 4, 9`. The difference goes down in proportion to the distance from the curve. (C) For the same `N`, `2sρ/(1-y)` goes to 1 as `s` grows.
