---
rg: 2
id: crystal-fluctuations-depend-locally-on-the-springs-proof
kind: route
title: "Differentiate the variance along the flow of the Helffer-Sjöstrand field, so that every term has two factors that start at the particle, and follow each label through its own semigroup"
target: crystal-fluctuations-depend-locally-on-the-springs
requires: []
---

Notation of the claim. All fields have components indexed by sites ("labels") and depend on `v`; `|X|_q` is the norm in `L^q` of the measure. `∇* = -div + ∇H·` is the adjoint of `∇`. `L = ∇*∇ = -Δ + ∇H·∇` acts on functions of `v`, and on fields component by component. `Hess = Hess H = Σ_a D_a* U_a''(D_a v) D_a + s`, and `A = Σ_a D_a* n_a⊗n_a D_a`, so `Hess = A + s + D* m(v) D` with `|m| ≤ δ`. By Korn's inequality `A ≥ c Σ_a D_a* D_a`, hence also `Hess ≥ c D*D + s`.

    S = (L + Hess)^{-1},      Cov(F, G) = E <∇F, S∇G>,      S∇G = ∇ L^{-1}(G - EG).                       (HS)

Since `L ≥ 0`, `S ≤ (cD*D + s)^{-1}`; this is the Brascamp-Lieb inequality. So linear functions of `v` have Gaussian tails, and `|v_x|_q, |D_a v|_q ≤ C_q`.

## 1. Kernels

For `t ≥ 0` let `k^j_t(h) = (1+t)^{-j/2} (1 + h/√(1+t))^{-20} e^{-ch/ρ} e^{-st/2}`. Two facts are used all the time:

    ∫_0^∞ k^j_t(h) dt ≤ C (1+h)^{2-j} e^{-ch/ρ}  (j ≥ 3),       Σ_x k^j_t(x) ≤ C (1+t)^{(3-j)/2}.              (1)

**Lemma 1.** Let `P_t = e^{-t(L+Hess)}`. As operators on `L^q`, `2 ≤ q ≤ ∞`, the entries of `D P_t D*`, of `D P_t` and `P_t D*`, and of `P_t` are bounded by `C k^5_t`, `C k^4_t` and `C k^3_t`.

*Proof.* Let `P°_t = e^{-tL} ⊗ e^{-t(A+s)}`. The first factor is a contraction of every `L^q`. The second one has constant coefficients, and by Fourier series its kernel is bounded by `k^3_t`, with one more factor `(1+t)^{-1/2}` for every `D`; the factor `e^{-st}` is cut into three parts: `e^{-st/2}` stands in `k^j_t`; `e^{-st/4}` gives, with the Gaussian factor, `e^{-ch/ρ}`, since `h²/Ct + st/4 ≥ ch/ρ`; and `e^{-st/4}` is to spare. (The constant field on the torus of labels does no harm, since the side is at least `r²`.) By Duhamel's formula

    P_t = P°_t - ∫_0^t P°_{t-w} D* m D P_w dw.

The kernels are stable: for `j = 3, 4, 5`

    ∫_0^t Σ_x k^5_{t-w}(y-x) k^j_w(x-z) dw ≤ C log(2+t) k^j_t(y-z).

For the leg with the longer time has its full size and can be taken out of the sum, and the other one sums to `(1+w)^{(3-j)/2}` or `(1+t-w)^{-1}`. If `h = |y-z| > √t`, one of the two legs has to reach `h/2`, and `w^{10-j/2} h^{-20}` grows with `w`. The exponential factors multiply. For `DP_t` start with `DP°_{t-w}D*`; for `P_t` start with `P°_{t-w}D*` and end with `DP_w`, which gives `∫ k^4 * k^4 ≤ C k^3_t` in the same way. Let `C_1` be a large absolute constant. For `t ≤ C_1r^5` the series in the number of insertions converges, since `C δ log(2+t) ≤ 1/2` for small `c_0`. For `t > C_1r^5` write `P_t` as a product of `n` operators `P_w` with `C_1r^5/2 ≤ w ≤ C_1r^5`. Each of them has the factor `e^{-sw/4} ≤ e^{-C_1r^3/8}` to spare. For `r ≥ 2` and large `C_1` the product of these `n` factors beats the product of the `n` constants `C` and the powers of `n` that come from `(1+t)/(1+w)`. ∎

**Several labels.** On fields with labels `y, z, ...` one has the semigroup of `L + Hess_y + Hess_z + ...`, each `Hess` acting on its own label. In the expansion the constant parts of one label pass through everything that acts on `v` or on other labels. The insertions on the different labels are ordered in time only within each label, since the sum over all mutual orders fills the product of the simplices. The same holds if labels are evaluated or summed against bounded functions of `v` at some time while others run on. Hence:

> **Rule.** A label that starts at a bond `c` with `D_c*`, runs for the total time `w` and is evaluated at `x`, contributes a factor `C k^4_w(x-c)`; if it ends with `D_b`, a factor `C k^5_w(b-c)`. The factors of the labels multiply, and the times are integrated at the end.

By (1), and since of two distances that add up to `h` one is at least `h/2`:

    k∘k ≲ k,    k is bounded on ℓ² and on ℓ^∞ up to logarithms,    Σ_a g_3(a)² k(a,b) ≲ g_3(b)²,
    Σ_z g(z)² (1+|z-b|)^{-6} e^{-c|z-b|/ρ} ≲ g(b)²,  and the same with g_3.                                   (2)

From now on `e^{-c·/ρ}` is not written; every bound below contains it for all distances that occur. `h_y` etc. are at least 1, and distances `|x-y|` stand for `1+|x-y|`.

## 2. Two exact formulas

Fix a component of `v_i` and let `1_i` be the constant field that is this unit vector at `i`. For `G = ∂_u H` let

    f = S 1_i,   F_{yx} = ∂_y f_x,   V = S∇G,   M = ∇V  (symmetric),
    ζ = D²G - V·∇Hess,   ζ' = 2D²G - V·∇Hess,   ξ = ζ f + 2∇*(M F),
    ω = (1/2) L^{-1}(f_i - E f_i) + (1/4)(|f|² - E|f|²).

`ζ` and `ζ'` are diagonal in the bonds: `ζ_a = b_a'' - U_a'''[D_a V]`. The variance of the component is `E f_i`, and

    Var'  = - E<f, ζf> - 2 E tr(M F Fᵀ),                                                                     (3)
    Var'' = 2 E<ξ, Sξ> - 6 E|MF|² + E<f, (2V·∇D²G - VV:∇²Hess) f>
            + 2 E<ζ'V, ∇ω> + 4 E tr(M M ∇²ω) - Cov(|v_i|², ∂_u G),                                            (4)

in the last term only the same component of `v_i`.

*Proof.* Let `𝒟 = ∂_u - V·∇`. By (HS), `d/du E F_u = E 𝒟F_u` for every function `F_u`. One computes

    L(V·∇f) = V·∇(Lf) + (∇G - 2 Hess V)·∇f - 2 M:∇²f,       ∇*(MF) = (∇G - Hess V)·∇f - M:∇²f,

using `LV = ∇G - Hess V`. With `(L+Hess) f = 1_i`, and in the same way with `(L+Hess)V = ∇G`,

    𝒟f = -Sξ,        𝒟V = -S(ζ'V + 2∇*(MM)) + S∇∂_uG.                                                       (5)

So `Var' = E(𝒟f)_i = -E<f,ξ>`, which is (3). Next, `𝒟ζ = ∂_uD²G - 2V·∇D²G + VV:∇²Hess - (𝒟V)·∇Hess`, `𝒟F = -∇Sξ + MF` and `𝒟M = ∇𝒟V + MM`. Differentiate (3). Everything that contains `∂_uG`, inside `𝒟V` too, adds up to `-Cov(|v_i|², ∂_uG)`, since it is what (3) gives for `∂_uG` in the place of `G`. The rest is the first line of (4) and, with `X = 𝒟V` without its last term,

    E<X, <f, ∇Hess f> - 2∇*(FFᵀ)>.

Now `∇*(FFᵀ) = ∇w + (1/2)<f, ∇Hess f>` with `w = f_i - (1/2)<f, Hess f> - (1/2)|F|²`, because `Lf_x = (1_i - Hess f)_x`. So this is `-2E<X,∇w>`. Finally `L|f|² = 2f_i - 2<f, Hess f> - 2|F|²`, so `w = Lω + const` and `S∇w = ∇ω`. ∎

(3) and (4) were also compared with direct differentiation for two variables on grids: they agree to within the error of the grid.

## 3. Size of the fields

Let `B_a = β_a + ν (kβ')_a`; in part 2 of the claim `kβ' ≲ γ`. By Lemma 1, and as `|b_a'(D_a v)|_q ≲ β'_a`,

    |f_x|_∞ ≲ 1/h_x,   |D_a f|_∞ ≲ g(a),   |D_a V|_q ≲ (kβ')_a,   |ζ_a|_q, |ζ'_a|_q ≲ B_a.                    (6)

`M` and `F` solve `(L + Hess_y + Hess_z) M = ζ` and `(L + Hess_y + Hess_x) F = -Σ_c D_c*D_c* U_c''' D_c f`. By the rule, with `∫ k^4_t(y-b) k^4_t(z-b) dt ≤ C (|y-b|+|z-b|)^{-6}`,

    |M_{yz}|_q ≲ Σ_b B_b (|y-b|+|z-b|)^{-6},      |F_{yx}|_∞ ≲ ν |x-y|^{-3} min(g(x), g(y)).                    (7)

For the second one sum `ν g(c)(|y-c|+|x-c|)^{-6}` over `c`: near `y`, near `x`, near `i`.

**(a)** `E|MF|² ≲ ν² Σ_b g(b)² B_b²`, `E|M g|² ≲ Σ_b g(b)² B_b²` and `E|M g_3|² ≲ Σ_b g_3(b)² B_b²`, where `(Mg)_{yz} = M_{yz} g(z)`. By (7) `|(MF)_{yx}| ≲ ν Σ_z |M_{yz}| g(z) |z-x|^{-3}`, and `k` is bounded on `ℓ²`; so the first follows from the second. For this, `Σ_b (|y-b|+|z-b|)^{-6} ≤ C|y-z|^{-3}` and Cauchy-Schwarz give `(Σ_b B_b(..)^{-6})² ≤ C|y-z|^{-3} Σ_b B_b² (|y-b|+|z-b|)^{-6}`. The sum over `y` is `≲ |z-b|^{-6}`. Use (2).

**(b)** `|(FFᵀ)_{yz}|_∞ ≲ ν² |y-z|^{-3} g(y) g(z)`, by (7).

**(c)** `|D_b∇ω|_∞ ≲ ν h_b^{-3}`. One has `∇ω = (1/2)S∇f_i + (1/2)Σ_x f_x∇f_x`. In the second part the label `x` is summed against `f_x`, and `Σ_x k^4_t(x-c)/h_x ≤ C(1+t)^{-1/2}/h_c`. So it is at most `ν Σ_c g(c) h_c^{-1} ∫ k^5_t(b-c)(1+t)^{-1/2}dt ≲ ν Σ_c h_c^{-3} |b-c|^{-4} ≲ ν h_b^{-3}`. In the first part both labels start at `c`; one is evaluated at `i` after the time `t`, the other runs for `t+w`. This gives

    ν Σ_c g(c) ∫∫ k^5_{t+w}(b-c) k^4_t(i-c) dt dw ≲ ν Σ_c h_c^{-4} (h_c+|b-c|)^{-3} ≲ ν h_b^{-3}.

**(d)** `|(∇²ω - (1/2)FFᵀ)_{yz}|_∞ ≲ ν² |y-z|^{-3} h^{-3}`, `h = max(h_y,h_z)`. This is the longest step. Section 4.

## 4. Proof of (d)

`∇²ω - (1/2)FFᵀ = (1/2)Σ_x f_x ∂_y∂_z f_x + (1/2)∂_y(S∇f_i)_z`. Differentiate the equation of `F` once more: `K_{yzx} = ∂_y∂_z f_x` solves

    (L + Hess_y+Hess_z+Hess_x) K = - Σ_c D_c*D_c*D_c* U_c'''' D_c f - Σ_c [ D_c*D_c* U_c''' D_c F, for the three pairs of labels ],

and `∂_y(S∇f_i)_z` solves the equation with the labels `y, z` and the source `K_{yzi} - Σ_c D_c*D_c*U_c'''D_c S∇f_i`. By the rule every term is a sum over one bond `c` with the factor `ν² g(c)`, or over two bonds `b, c` with `ν² g(b)`, where one label runs from `b` to `c`. Let `Y = |y-b|` or `|y-c|` and so on. In each case the integral over the times is elementary: a label that covers the distance `X` in the time `w` forces `w ≥ X²`, up to a factor that is absorbed by the power 20. `R = |y-z|`.

*First part, `x` summed against `f_x`.*
* `U''''` at `c`: `Σ_c h_c^{-3} (|y-c|+|z-c|)^{-7}`.
* `y, z` from `c`, `x` from `b`: `Σ_{b,c} h_b^{-3} |b-c|^{-3} (|y-c|+|z-c|)^{-7}`, and `Σ_b h_b^{-3}|b-c|^{-3} ≲ h_c^{-3}`. As before.
* `x, z` from `c`, `y` from `b`: `Σ_{b,c} h_b^{-2} h_c^{-1} (|b-c|^{-3} + |z-c|^{-3}) W^{-7}`, `W = |b-c|+|y-b|+|z-c| ≥ R`. And the same with `y, z` exchanged.

*Second part, `x` evaluated at `i`, after which `y` and `z` run on.*
* `U''''` at `c`: `Σ_c h_c^{-4} (h_c+|y-c|+|z-c|)^{-6}`.
* `y, z` from `c`, `x` from `b`, evaluated after the label from `b` has reached `c`: `Σ_{b,c} h_b^{-2} [ |b-c|^{-3}(h_b+h_c)^{-2}(h_c+Q)^{-6} + (h_b+h_c)^{-5} Q^{-4}(h_c+Q)^{-2} ]` with `Q = |y-c|+|z-c|`. The sum over `b` gives `Σ_c h_c^{-4} Q^{-4} (h_c+Q)^{-2}` as a bound for both.
* the same, evaluated before: `Σ_{b,c} h_b^{-4}(h_b+|b-c|)^{-3} Q^{-6} ≲ Σ_c h_c^{-3} Q^{-6}`.
* `x, z` from `c`, `y` from `b`: `Σ_{b,c} h_b^{-2}h_c^{-2} [ |b-c|^{-3} W'^{-6} + (h_c+|z-c|)^{-2} W'^{-7} ]`, `W' = h_c+|b-c|+|y-b|+|z-c| ≥ h/3`. And with `y, z` exchanged.

*The sums.* Let first `R < h/4`, so `h_y` and `h_z` are of order `h`, and let the sums with `Q` or `W` be cut into dyadic parts of size `p ≥ R`. For `p < h/8` all sites involved are at distance about `h` from `i`, and the parts are at most `h^{-3} p^{-4}`, `h^{-3} p^{-7} p^3 = h^{-3}p^{-4}`, `h^{-7}`, `h^{-6} p^{-1}`, `h^{-3} p^{-3}` in the order of the list. For `p ≥ h/8` the sites may be near `i`; the sums over them converge, up to logarithms, and the parts are at most `p^{-7}`, `p^{-6}h^{-1}`, `h^{-6}`, `h^{-6}`, `h^{-6}`. The last item of the list is `≲ h^{-6}` in all cases. So everything is `≲ R^{-3}h^{-3}`; the worst one is `Σ_c h_c^{-3}Q^{-6}`. If `R ≥ h/4`, then `Q, W ≥ R`, and in the same way all sums are `≲ R^{-6}`. ∎

## 5. Parts 1 and 2 of the claim

*Part 1.* In (3) the first term is at most `Σ_a g(a)² |ζ_a| ≲ Σ_a g(a)²β_a + ν Σ_a g(a)²(kβ')_a`, and `Σ_a g(a)²k(a,b) ≲ g_3(b)²`. For the second use (7), (b), `g(y)g(z) ≤ g(y)²+g(z)²` and (2): it is `≲ ν² Σ_b g(b)² B_b`.

*Part 2.* The terms of (4), one after the other, with `B ≲ β + νγ`.
1. `<X, S X>` is a quadratic form, so `E<ξ,Sξ> ≤ 2E<ζf,Sζf> + 8E<∇*(MF), S∇*(MF)>`. Here `DSD* ≤ C` and `∇S∇* ≤ 1`, since `S ≤ (∇*∇)^{-1}`. This gives `Σ_a g(a)²B_a²` and `E|MF|²`.
2. `E|MF|²`: see (a).
3. `Σ_a g(a)² (ν β_a γ_a + ν² γ_a²)`.
4. By (c): `Σ_a B_a γ_a ν g_3(a)²`.
5. `(1/2)FFᵀ` gives `2E|MF|²`. For the rest use (d), `h^{-3} ≤ (h_y h_z)^{-3/2}`, that `k` is bounded on `ℓ²`, and (a): `ν² E Σ_{x,y,z} |M_{xy}||M_{xz}| g_3(y)g_3(z)|y-z|^{-3} ≲ ν² E|M g_3|² ≲ ν² Σ_b g_3(b)²B_b²`.
6. Part 1 for `b̈`.

Since `g ≤ g_3` and `ν ≤ 1`, the sum is what is claimed. ∎

## 6. Part 3 of the claim

`G` is linear in the `Y_a`, so let only one `Y = Y_a` be different from 0, `|Y| = 1`, `a = (x,y)`. Then

    ∇G = D_a*( U_a''(D_a v) Y v̄_a ) + (1/2)(1_x + 1_y) Yᵀφ,      φ = U_a'(D_a v),   Eφ = 0.

**`|D_c V|_2 ≲ |c-a|^{-3}`.** For the first part of `∇G` this is Lemma 1. For the second one we need that `φ` has mean 0. By Lemma 1 `|∇e^{-tL}φ|_2 = |P_t∇φ|_2 ≤ C |k^4_t|_{ℓ²} ≤ C(1+t)^{-5/4}`, so `|e^{-tL}φ|_2² = 2∫_t^∞ |∇e^{-wL}φ|_2² dw ≤ C(1+t)^{-3/2}`. In Duhamel's formula the term without insertion is at most `∫ k^4_t(c-a)(1+t)^{-3/4}dt ≲ |c-a|^{-7/2}`. With the first insertion at the bond `b` one gets `Σ_b k(c,b)|b-a|^{-7/2} ≲ |c-a|^{-3}`. Unlike the bounds in Section 3, this one holds in `L²` only. That is enough: below, `D_cV` stands once in `ζ`, once in a source of `M` and once in `|N_c'|_2|D_cV|_2`, and all other factors there are bounded.

**`|Cov(|v_i|², G)| ≲ h_a^{-3}`.** This is `-Var'` in (3), which holds for every function `G`. The first term contains `U_a'''[D_af,D_af]·Yv̄_a`, of size `νh_a^{-4}`; `2U_a''D_af·Yf̄_a`, of size `h_a^{-3}`; and `Σ_c U_c'''[D_cV][D_cf,D_cf]`, at most `ν Σ_c h_c^{-4}|c-a|^{-3} ≲ νh_a^{-3}`. For the second term, `M` has the sources `D_a*D_a*U_a'''Yv̄_a`, `D_a*(1_x+1_y)U_a''Y` and `Σ_c D_c*D_c*U_c'''D_cV`. The second one gives `|M_{yz}| ≲ (|y-a|+|z-a|)^{-5}`. With (b), all of this is `≲ ν²h_a^{-3}`, as in Part 1.

**The vector `j`.** For every function `J` one has `Cov(∇H, J) = E∇J`. Take `J = G - j·v` and write `U_c'(z) = U_c'(0) + U_c''(0)z + N_c(z)`, so `|N_c'(z)| ≲ ν|z|`. As `Cov(v,J) = 0`, `j = E∇G - D*Cov(N(Dv), J)`. The first part of `E∇G` is `D_a*` of a vector of size `≲ ν`, because `E v̄_a = 0`; the second part is 0. So `j = D*q` with

    |q_c| ≤ C(log 2r)^C ν k(c,a) + C δ Σ_b k(c,b)|q_b|,

where the first term contains `|N_c'|_2|D_cV|_2` and the second one uses `|N_c'| ≤ 2δ`. Since `k∘k ≤ C log(2r) k` and `δ log 2r` is small, iteration gives `|q_c| ≲ νk(c,a)`. By Part 1 with `β = 0`, `β' = |q|`: `|Cov(|v_i|², j·v)| ≲ ν Σ_c g_3(c)²|q_c| ≲ ν² g_3(a)²`. ∎

## 7. Part 4 of the claim

`d/du E N = E 𝒟N = E[∂_uN - N'·D_aV]`, which gives the first bound. Next

    𝒟²N = ∂_u²N - 2∂_uN'·D_aV + N''[D_aV,D_aV] - N'·D_a𝒟V.

The first three terms are `≲ ν(β_a² + β_aγ_a + γ_a²)`. For the last one use (5). `S∇∂_uG` gives `ν(kα')_a`, and `Sζ'V` gives `ν Σ_b k(a,b)B_bγ_b ≲ ν(k(β²+γ²))_a`. What is left is `E<X, ∇*(MM)> = E<∇X, MM>` with `X = S D_a*N'(D_av)`. As for `F`,

    |D_cX|_q ≲ νk(c,a),     |∇X_{yz}|_q ≲ ν(|y-a|+|z-a|)^{-6} + ν²Σ_c k(c,a)(|y-c|+|z-c|)^{-6}.

Let `m_y² = Σ_x |M_{yx}|_4²`, so `m_y² ≲ Σ_b B_b²|y-b|^{-6}` as in (a). Then `Σ_{y,z}(|y-c|+|z-c|)^{-6}m_ym_z ≤ (Σ_y |y-c|^{-3}m_y)² ≲ Σ_y|y-c|^{-3}m_y² ≲ (kB²)_c`. With `c = a`, and with `k∘k ≲ k` for the other part, this is `≲ ν(k(β²+γ²))_a`. ∎

## 8. The case `s ≥ 1`

Then `ρ = 1`, and `e^{-st/2}` cuts every integral over a time at `1/s`. So every `S` brings a factor `1/s`, and all kernels fall like `h^{-20}`. Each term of (3) and (4) contains `f` twice, or `F`, which contains it. In `∇ω` and `∇²ω` this is `f` together with one more integral over a time. So there is a factor `s^{-2}` everywhere in 1, 2 and 3. ∎
