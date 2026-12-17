---
rg: 2
id: square-decay-keeps-the-return-probability-proof
kind: route
title: "Carry the normalized heat kernel of H to a positive definite function on G and read it as a density at the bottom of the spectrum"
target: square-decay-keeps-the-return-probability
requires: []
---

Notation is as on the claim page. Let `μ` be the step distribution of the lazy walk on `G`: `μ(1) = 1/2` plus the uniform distribution on `S_G` with weight 1/2; and `ν` the same for `H`. `λ` is the left regular representation, `Δ = 1 - λ(μ)` in `L(G)`; its spectrum lies in `[0,1]`. `N_G(x) = τ(1_[0,x](Δ))` is the spectral distribution. We write `y_g = θ(u_g)` and `y_g(h)` for its coefficients. The `y_g`, `g` in `G`, are orthonormal in the Hilbert space of `L(H)`.

## 1. The main inequality

**Lemma.** *Let `m: H -> [0,1]` be positive definite with `m(1) = 1` and `V = Σ_h m(h) < ∞`. Let `δ = max over s in S_G of Σ_h |y_s(h)|^2 (1 - m(h))`. Then*

    N_G(δ)  >=  1/(2V).                                                                     (1.1)

*Proof.* Let `T: L(H) -> L(H)` be the unital completely positive map with `T(u_h) = m(h) u_h`. Let

    n(g)  =  τ(T(y_g) y_g*)  =  Σ_h |y_g(h)|^2 m(h).

*`n` is positive definite.* Let `g_1, ..., g_r` be in `G`, `c_1, ..., c_r` complex numbers and `y_i = y_(g_i)`. The matrix `[T(y_i* y_j)]` is positive, so it is a finite sum of matrices `[b_i* b_j]`. For each of them `Σ_(i,j) c̄_i c_j τ(b_i* b_j y_j* y_i) = τ(z* z) >= 0`, where `z = Σ_j c_j b_j y_j*`. The sum is `Σ_(i,j) c̄_i c_j n(g_i^(-1) g_j)`.

Also `n >= 0`, `n(1) = 1`, and by Bessel's inequality `Σ_g |y_g(h)|^2 <= 1` for every `h`; so `Σ_g n(g) <= Σ_h m(h) = V`. So `ρ = λ(n) = Σ_g n(g) λ_g` is an operator in `L(G)` with `ρ >= 0`, since `n` is positive definite, with `||ρ|| <= V`, and with `τ(ρ) = 1`. Since `n` is symmetric,

    τ(ρ Δ)  =  Σ_s μ(s) (1 - n(s))  <=  δ/2.

Let `E = 1_[0,δ](Δ)`. Since `Δ >= δ` on the complement of `E`, `τ(ρ (1 - E)) <= 1/2`. (If `δ = 0`, then `ρΔ = 0`, and `ρ(1 - E) = 0`.) So `1/2 <= τ(ρE) <= V τ(E)`. ∎

## 2. The heat kernel of `H`

Let `q_n = p^H_n = ν^(*n)(1)` and `b = 2 |S_H|`. Since the walk is lazy, `λ(ν)` is a positive operator, so `q_n` is the `n`-th moment of a probability measure on `[0,1]`. So `q_(n+1)/q_n` is nondecreasing (Cauchy and Schwarz), and `κ_n = 1 - q_(2n+1)/q_(2n)` is nonincreasing. From `-log q_(2n) = Σ over 0 <= j < 2n of -log(q_(j+1)/q_j)`, where each term is at least `κ_n`, we get

    2n κ_n  <=  -log q_(2n).                                                                (2.1)

If `H` is amenable, then `q_(n+1)/q_n -> 1` by Kesten, so `κ_n -> 0`.

Let `m = ν^(*2n)/q_(2n)`, and `ξ = ν^(*n)/||ν^(*n)||_2`. Since `ν` is symmetric, `m(h) = <λ_h ξ, ξ>`. So `m` is positive definite, `0 <= m <= 1 = m(1)`, and `V = 1/q_(2n)`. Also `Σ_h ν(h) (1 - m(h)) = κ_n`, so `1 - m(s) <= b κ_n` for `s` in `S_H`. Since `2(1 - m(h)) = ||λ_h ξ - ξ||^2`, the triangle inequality gives `1 - m(h) <= |h|^2 b κ_n`; and `1 - m(h) <= 1`. So for `0 < p <= 2`

    1 - m(h)  <=  (|h|^2 b κ_n)^(p/2).                                                      (2.2)

## 3. Theorems 1 and 2

Let `Σ_h |h|^p |y_s(h)|^2 <= A` for `s` in `S_G`. By (2.2) `δ <= A (b κ_n)^(p/2) =: δ_n`. The even moments of `λ(μ) = 1 - Δ` are at least the part from `Δ <= δ_n`. So by (1.1), if `δ_n <= 1/2`, for all `l`

    p^G_(2l)  =  τ((1 - Δ)^(2l))  >=  (1 - δ_n)^(2l) N_G(δ_n)  >=  (1/2) exp(-4 l δ_n) q_(2n),            (3.1)

since `1 - x >= e^(-2x)` for `0 <= x <= 1/2`.

*Theorem 1.* Let `p = 2`, `l = n`, and `n` so large that `δ_n = A b κ_n <= 1/2`. By (2.1) `4n δ_n = 2Ab · 2n κ_n <= -2Ab log q_(2n)`. So `p^G_(2n) >= (1/2) q_(2n)^(1 + 2Ab)`, and `2Ab = 4 |S_H| A`. ∎

*Theorem 2.* By (2.1) `κ_n <= (C/2) n^(γ-1)`. So `δ_n <= C_1 n^(-(1-γ)p/2)`. For given `l` let `n` be the integer part of `l^(1/a)`, `a = γ + (1-γ)p/2`. Then `l δ_n` and `-log q_(2n)` are both at most `C_2 n^γ`, for large `l`, and `n^γ <= l^(γ/a)`. So `p^G_(2l) >= exp(-C' l^(γ'))` with `γ' = γ/a`, that is `1/γ' - 1 = (p/2)(1/γ - 1)`. ∎

*The lamplighters.* For `γ = d/(d+2)` we have `(1-γ)/γ = 2/d`. An embedding of `L(G_(d'))` in `L(G_d)` with finite `p`-th moments gives `2/d' >= (p/2)(2/d)`, so `p <= 2d/d'`.

## 4. Theorem 3

Choose `ε > 0` with `c - 2ε > 0`; as `G` has subexponential growth, `Σ_g e^(-(c-2ε)|g|)` is finite. For `x` in `L(G)` let `|x|_ε = Σ_g e^(ε|g|) |x(g)|`. By Cauchy and Schwarz

    |x|_ε^2  <=  Σ_g e^(c|g|) |x(g)|^2 · Σ_g e^((2ε-c)|g|),

so `|θ(u_s)|_ε <= K` for some `K >= 1` and all `s` in `S_H`. Since `|gg'| <= |g| + |g'|`, `|xx'|_ε <= |x|_ε |x'|_ε`. So `|θ(u_h)|_ε <= K^n` for all `h` of length at most `n`. Let `L` be so large that `K e^(-εL) <= 1/2`. Then for `n >= 1` the coefficients of `θ(u_h)` at elements longer than `Ln` have sum at most `K^n e^(-εLn) <= 1/2`, and so the sum of their squares is at most `1/4`. So `3/4 <= Σ over |g| <= Ln of |θ(u_h)(g)|^2`. We sum over the `b_H(n)` elements `h` of length at most `n` and use Bessel's inequality for each `g`: `(3/4) b_H(n) <= b_G(Ln)`. ∎

## 5. The examples with tori

**No embedding of `L(Z^(d'))` in `L(Z^d)` with finite `p`-th moments for `d < d'`, `p >= 2d/d'`.** We may assume `p < 2`. In (1.1) let `m` be as in Section 2 with `H = Z^d`. Here `q_(2n) >= c n^(-d/2)`, and `κ_n <= C/n`, since `q_(2n) - q_(2n+1)` is an integral of `x^(2n) (1-x)` over the spectral measure and at most `C n^(-d/2-1)`. For `p < 2` we have more than (2.2): `n^(p/2) min(1, |h|^2 bC/n)` is at most `(bC)^(p/2) |h|^p` and tends to 0 for every `h`; so `δ = o(n^(-p/2))` by dominated convergence. On the other side `N_(Z^(d'))(x) <= C x^(d'/2)`. So `c n^(-d/2)/2 <= o(n^(-pd'/4))`, and so `pd'/4 < d/2`. ∎

**An isomorphism for `p < min(1, 2d/d')`.** `L(Z^d)` is `L^∞(T^d)`, `T = R/Z`, and the generators are the functions `e^(2πi x_j)`. Write the binary digits of `x_1, ..., x_d` in one sequence, first all first digits, then all second digits, and so on; and read the sequence as the digits of a point `β(x)` in `T^(d')` in the same way. `β` preserves the measure and is invertible up to null sets. Let `f = e^(2πi β(x)_j)`. Shift one coordinate `x_l` by `t`, where `0 < t <= 2^(-r)`. For `i <= r` the digits of `x_l` at the places `1, ..., i` stay the same outside a set of measure at most `2^i t`. If the first change is at place `i`, then `β(x)` changes by at most `C 2^(-id/d')`. So

    ||f(· + t) - f||_2^2  <=  C Σ over 1 <= i <= r of 2^(i-r) 2^(-2id/d')  +  C 2^(-2rd/d')  <=  C' r 2^(-r min(1, 2d/d')).

The sum of `|f̂(k)|^2` over `|k_l| >= K` is at most a constant times the largest value of the left side for `0 < t <= 1/K`, since the mean of `|e^(2πikt) - 1|^2` over `0 <= t <= 1/K` is at least a positive constant for `|k| >= K`. So `Σ_k |k|^p |f̂(k)|^2 < ∞` for `p < min(1, 2d/d')`. For `d < d'` the inverse map has finite `p`-th moments for all `p < 1`, by the same estimate with `d` and `d'` exchanged. ∎

**The groups `Z^d ≀ Z`.** `L(Z^d ≀ Z)` is the crossed product of `L^∞((T^d)^Z)` by the shift. The map `β` at each place commutes with the shift. So it gives an isomorphism `L(Z^(d') ≀ Z) -> L(Z^d ≀ Z)` that maps the generator of `Z` to itself, and the generators of the lamp `Z^(d')` at 0 to the functions `f` of the lamp `Z^d` at 0. The length of an element `k` of this lamp in `Z^d ≀ Z` is its length in `Z^d`. So the moments are those that we have computed. ∎
