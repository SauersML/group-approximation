---
rg: 2
id: two-pair-laws-of-symmetries-proof
kind: route
title: Maximize τ(BC) for fixed laws, use the first and the second derivative, and finish with the interlacing theorem of Fan and Pall
target: two-pair-laws-of-symmetries-have-matrix-models
requires: []
---

`|x|^2 = τ(x*x)`. All traces are faithful and normal. On a corner `zN` we use the restriction of `τ`, which is not normalized.

## 1. It is enough to find one triple with a large value

Fix the laws of `(A, B)` and `(A, C)`. A triple of symmetries in a tracial algebra is given, as far as traces of words are concerned, by a trace on the group algebra of `Z_2 * Z_2 * Z_2`. The traces with our two pair laws form a compact set, and `τ(BC)` is continuous on it. So it has a largest value `m_+` and a smallest value `m_-`.

**Claim.** *There is a triple in `R^ω` with these pair laws and `τ(BC) = m_+`.*

The claim is enough. Apply it to `(A, B, -C)`: the law of `(A, -C)` is given by the law of `(A, C)`, so there is also a triple in `R^ω` with the value `m_-`. The direct sum of the two triples, with weights `t` and `1 - t`, embeds into `R^ω`, has the same pair laws, and the value `t m_+ + (1 - t) m_-`. This takes all values between `m_-` and `m_+`.

So let `(A, B, C)` be a triple with `τ(BC) = m_+`, and let `N` be the von Neumann algebra that it generates. Let `M = N * L(Z)` be the free product with the group algebra of `Z`, with the free product trace, and let `g` be the generator of `Z`. It is a unitary with `τ(g^k) = 0` for `k ≠ 0`.

## 2. The first derivative

Let `H = H*` in `M` commute with `A`, and let `u_t = exp(itH)`. Then `(A, B)` and `(A, u_tCu_t*)` have the given laws. So `f(t) = τ(B u_tCu_t*)` is largest at `t = 0`. From `f'(0) = iτ(B[H, C]) = iτ(H[C, B]) = 0` for all such `H` we get for `K = [B, C]`

`AKA = -K`,

because `K + AKA` commutes with `A` and has inner product 0 with all `H`. Also `BKB = -K` and `CKC = -K` for every commutator `K = BC - CB`. And `K* = -K`. So `|K|^2 = -K^2` commutes with `A, B, C`. Let `z_1` be the support projection of `K` and `z_2 = 1 - z_1`. Both are central in `N`.

## 3. The part where B and C do not commute

On `z_1N` let `K = J|K|` be the polar decomposition. `J` is a unitary there, `J* = -J`, and `J` anticommutes with `A, B, C`. So `S = iJ` is a symmetry that anticommutes with `A, B, C` and commutes with `AB` and `AC`. Let `e = (z_1 + S)/2`, `u = eAB` and `w = eAC`. These are unitaries of `eNe`. Since `A` exchanges `e` and `z_1 - e`, the other part of `AB` is `A(eBA)A = Au*A`, and similarly for `AC`. As `BC = (AB)*(AC)`, we get, for the part in `z_1`,

`τ(z_1BC) = τ(u*w) + τ(uw*) = 2 Re τ(u*w)`,  `τ(z_1(AB)^n) = 2 Re τ(u^n)`,  `τ(z_1(AC)^n) = 2 Re τ(w^n)`,

and `z_1A, z_1B, z_1C` have trace 0. So the pair laws of this part depend only on the laws of `|arg u|` and `|arg w|`, with `arg` in `(-π, π]`.

The spectral projections of `u` and `w` give a positive measure `π` on `(-π, π]^2` by `π(I × I') = τ(E_u(I)E_w(I'))`; its marginals are the laws of `arg u` and `arg w`. So

`Re τ(u*w) = ∫ cos(s - t) dπ(s, t) ≤ ∫ cos(|s| - |t|) dπ(s, t)`,

as `sin s sin t ≤ sin|s| sin|t|`. Let `π'` be the image of `π` under `(s, t) -> (|s|, |t|)`, a measure on `[0, π]^2`. In the algebra of 2 by 2 matrices over `L^∞([0, π]^2, π')` take

`A' = (0, 1; 1, 0)`,  `B' = (0, e^{-is}; e^{is}, 0)`,  `C' = (0, e^{-it}; e^{it}, 0)`.

Then `A'B' = diag(e^{is}, e^{-is})` and `A'C' = diag(e^{it}, e^{-it})`. So this triple has the same pair laws as `(z_1A, z_1B, z_1C)`, and its value is `2∫ cos(s - t) dπ' ≥ τ(z_1BC)`. It lies in an algebra of type I.

## 4. The part where B and C commute: the second derivative

On `z_2N` let `P, Q, e, e'` be the projections on which `(B, C)` is `(1, 1)`, `(-1, -1)`, `(1, -1)`, `(-1, 1)`. Their sum is `z_2`. Let `H = H* = z_2H` in `M` commute with `A`. Then `f''(0) ≤ 0`, and

`f''(0) = -τ(B[H, [H, C]]) = τ([H, B][H, C])`.

In blocks with respect to `P, Q, e, e'`, the block of `[H, B]` at `(k, l)` is `(b_l - b_k)H_{kl}`, where `b_k` is the value of `B`. So `τ([H, B][H, C]) = -Σ_{k,l} (b_l - b_k)(c_l - c_k)|H_{kl}|^2`. The products are `4` for the pair `P, Q`, `-4` for the pair `e, e'`, and 0 otherwise. Hence

`|P H Q| ≥ |e H e'|`  for all `H = H* = z_2H` in `M` that commute with `A`.   (1)

**Suppose that `e ≠ 0` and `e' ≠ 0`.** Let `y = e g e'`, `x = y + y*` and `H = x + AxA`. This `H` is allowed. Since `g` is free from `N`, for `a, b, c, d` in `N`

`τ((agb)* (cgd)) = τ(a*c) τ(db*)`,  `τ((agb)* (cg*d)) = 0`.   (2)

Let `m = τ(e)`, `m' = τ(e')`, and

`α = |PAe|^2, β = |QAe|^2, γ = |eAe|^2`,  `α' = |PAe'|^2, β' = |QAe'|^2, γ' = |e'Ae'|^2`,  `δ = |eAe'|^2`.

As `A` is unitary and commutes with `z_2`, `α + β + γ + δ = m` and `α' + β' + γ' + δ = m'`. By (2)

`|PHQ|^2 = |PAe g e'AQ + PAe' g* eAQ|^2 = αβ' + α'β`,

`|eHe'|^2 = |ege' + eAe g e'Ae' + eAe' g* eAe'|^2 = mm' + 2τ(Ae)τ(Ae') + γγ' + δ^2`.

By Cauchy-Schwarz `|τ(Ae)| ≤ (mγ)^{1/2}` and `|τ(Ae')| ≤ (m'γ')^{1/2}`. So the second number is at least `((mm')^{1/2} - (γγ')^{1/2})^2 + δ^2`. For the first,

`αβ' + α'β ≤ (α + β)(α' + β') = (m - γ - δ)(m' - γ' - δ) ≤ (m - γ)(m' - γ') ≤ ((mm')^{1/2} - (γγ')^{1/2})^2`,

where the last step is `mγ' + m'γ ≥ 2(mm'γγ')^{1/2}`. With (1) all these inequalities are equalities. So:

* `δ = 0`, that is `eAe' = 0`, and `mγ' = m'γ`;
* `eAe = λe` and `e'Ae' = -λe'` for a real number `λ` with `|λ| ≤ 1`. If `γ = 0`, then `γ' = 0` and `λ = 0`. If `γ > 0`, then `γ' > 0`, and equality in Cauchy-Schwarz gives `eAe = λe`, `e'Ae' = λ'e'` with `λ^2 = γ/m = γ'/m' = λ'^2`; the sign is opposite because `τ(Ae)τ(Ae') = -(mm'γγ')^{1/2}`;
* `αα' + ββ' = 0`. Since `α + β = (1 - λ^2)m` and `α' + β' = (1 - λ^2)m'`, for `|λ| < 1` we have either `β = α' = 0` or `α = β' = 0`.

*The blocks.* Let `|λ| < 1`, and say `β = α' = 0`; the other case is the same with `P` and `Q` exchanged. Then `Ae = λe + PAe`, and `(PAe)*(PAe) = e - (eAe)^2 = (1 - λ^2)e`. So `PAe = (1 - λ^2)^{1/2} v` with `v*v = e` and `vv* ≤ P`. From `A(Ae) = e` we get `Av = (1 - λ^2)^{-1/2}(e - λAe)`. So `A` maps the range of `h = e + vv*` into itself. So `h` commutes with `A`. It commutes with `B` and `C`, because `e` and `vv*` lie under their joint spectral projections. So `h` is central in `N`, and on it `A, B, C` are combinations of the matrix units `e, vv*, v, v*` with constant coefficients: `hN` is `M_2(C)`. In the same way there is a central projection `h' = e' + v'v'*` with `v'v'* ≤ Q`, and `h'N` is `M_2(C)`. We have `hh' = 0`. On the rest `z_2 - h - h'` only parts of `P` and `Q` are left, so `B = C` there, and this part of `N` is generated by two symmetries. If `|λ| = 1`, then `A` commutes with `e` and `e'`; take `h = e`, `h' = e'`.

An algebra that is generated by two symmetries is of type I, with blocks of size at most 2, since `XY + YX` is central in it. So in this case `z_2N` is of type I.

## 5. The nested part

Now suppose that `e = 0` or `e' = 0`. We may exchange `B` and `C`, so let `e' = 0`. Let `p, q, r` be the projections `z_2(1 + A)/2`, `z_2(1 + B)/2`, `z_2(1 + C)/2`. Then `r ≤ q`, and `τ(z_2BC) = τ(z_2) - 2(τ(q) - τ(r))`. We construct matrices with these properties. Let `t, m, s` be the traces of `z_2, q, r`.

Let `T = qpq`, and for a positive element `x` of a finite algebra let `λ_x` be its decreasing rearrangement: `λ_x(ξ)` is the smallest norm `‖fxf‖` for projections `f` in the algebra whose complement has trace at most `ξ`. Let `λ = λ_T` on `[0, m)`, taken in `qNq`, and `μ = λ_{rTr}` on `[0, s)`, taken in `rNr`. Put `λ = 0` on `[m, ∞)`. Then

`λ(ξ) ≥ μ(ξ) ≥ λ(ξ + m - s)`  for `0 ≤ ξ < s`.   (3)

For the first, a projection `f ≤ q` with `τ(q - f) ≤ ξ` gives `f' = f ∧ r` with `τ(r - f') ≤ ξ` and `‖f'Tf'‖ ≤ ‖fTf‖`. For the second, a projection `f ≤ r` with `τ(r - f) ≤ ξ` has `τ(q - f) ≤ ξ + m - s`, and `f(rTr)f = fTf`.

For a large integer `D` let `k = ⌈mD⌉`, `l = ⌊sD⌋`, and

`λ_i = λ((i - 1/2)/D)` for `1 ≤ i ≤ k`,  `μ_j = μ((j - 1/2)/D)` for `1 ≤ j ≤ l`.

Since `k - l ≥ (m - s)D`, (3) gives `λ_i ≥ μ_i ≥ λ_{i+k-l}` for `1 ≤ i ≤ l`. By the theorem of Fan and Pall (*Imbedding conditions for Hermitian and normal matrices*, Canad. J. Math. 9 (1957), 298-304, Theorem 1) there is a selfadjoint `k × k` matrix `T_D` with eigenvalues `λ_1, ..., λ_k` whose upper left `l × l` block has the eigenvalues `μ_1, ..., μ_l`. (For `l = 0` and `l = k` this is trivial.) We have `0 ≤ T_D ≤ 1`.

Now we add dimensions to get a projection `p_D`. Let `G` be the number of `i` with `0 < λ_i < 1`. Let `c = τ(1_{(0,1)}(T))`, and let `a` be the trace of the part of `z_2 - q` on which `p = 1` and `p` commutes with `q`, that is, of `p ∧ (z_2 - q)`. In the block form of the pair `(p, q)`, the part of `z_2 - q` that belongs to blocks of size 2 has trace `c`. So `b = t - m - c - a ≥ 0`. On `C^k ⊕ C^G ⊕ C^{⌊aD⌋} ⊕ C^{⌊bD⌋}` let `q_D` be the projection onto `C^k`, and `r_D` the projection onto the first `l` coordinates of `C^k`. In a basis of eigenvectors of `T_D` pair each eigenvector with an eigenvalue `λ_i` in `(0, 1)` with one basis vector of `C^G`, and let `p_D` have on this pair the block `(λ_i, κ_i; κ_i, 1 - λ_i)` with `κ_i = (λ_i(1 - λ_i))^{1/2}`. On eigenvectors with eigenvalue 1 or 0 let `p_D` be 1 or 0, on the third summand 1, on the last 0. Then `p_D` is a projection, `q_Dp_Dq_D = T_D`, and `r_D ≤ q_D`.

Divide the unnormalized traces by `D` and let `D -> ∞`. The functions `λ, μ` are monotone and bounded, so the sums converge to integrals. We get for `n ≥ 1`

`Tr((p_Dq_D)^n)/D = Σ λ_i^n/D -> ∫ λ^n = τ((pq)^n)`,  `Tr((p_Dr_D)^n)/D = Σ μ_j^n/D -> ∫ μ^n = τ((pr)^n)`,

because `(rpr)^n = (rTr)^n`. Also `G/D -> c`, as the set `{0 < λ < 1}` is an interval of length `c`. So the traces of `q_D, r_D` and the size of the matrices, divided by `D`, tend to `m`, `s`, `t`, and `Tr(p_D)/D -> ∫ λ + ∫_{0<λ<1} (1 - λ) + a = τ(p)`. All words in two projections `p, q` have traces of the form `τ((pq)^n)`, `τ(p)`, `τ(q)`. So in an ultraproduct of these matrix algebras we get projections with the pair laws of `(p, q)` and `(p, r)`, with `r ≤ q`, and hence with the same value of `τ(BC)`. This ultraproduct embeds into `R^ω`.

## 6. The end

Replace `z_1N` by the triple of section 3. If `e` and `e'` are not 0, keep `z_2N`, which is of type I; otherwise replace it by the triple of section 5. The direct sum of the two parts, with their traces, embeds into `R^ω`. It has the pair laws of `(A, B)` and `(A, C)`, since these are the sums of the laws of the two parts. Its value is at least `τ(BC) = m_+`, so it is `m_+`. This proves the claim of section 1. ∎
