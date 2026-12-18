---
rg: 2
id: dislocations-hardly-add-weight-to-a-crystal-proof
kind: route
title: "Let a weak force on every particle go to zero, compare each particle far from the defects with a perfect crystal turned like its surroundings, and cancel the first order by the symmetry of the lattice"
target: dislocations-hardly-add-weight-to-a-crystal
requires: [crystal-fluctuations-depend-locally-on-the-springs]
---

**What the author is least sure of:** section 5, the linear parts of the springs, that is the terms `τ_a^u` in (14) and their derivatives in `u`. (An AI reader who had no part in this page has since read section 5 with this doubt in mind and found it right; see the record.)

`X ≲ Y` means `X ≤ C(log 2r)^C Y`. "Tool 1" to "Tool 4" are the four parts of `crystal-fluctuations-depend-locally-on-the-springs`. `d_x = 1 + dist(x, D)` for particles and bonds `x`. Because of the hard core

    #{x : d_x ≤ R} ≤ C|D|R³,      Σ_x d_x^{-4} ≤ C|D|.                                                       (1)

## 1. Two facts about strained crystals

**Korn.** The bonds around a free particle form tetrahedra and octahedra ("cells"). Let `K` be the union of all cells with a free vertex. Two of them do not overlap: if they had a common inner point, all their vertices would lie within distance `2√2` of a free vertex of the first, where the crystal is a piece of `Λ`. A face with a free vertex belongs to two cells of `K`. So for `v` with `v = 0` on `D`, the interpolation of `v` that is affine on tetrahedra and on the eight parts of each octahedron (at the centre: the mean of the six values), extended by 0 outside `K`, is a continuous function `v̂` on the torus. In one cell `Σ (n_e·D_e v)²` vanishes only for infinitesimal rigid motions, and these have `sym ∇v̂ = 0`. So by Korn's inequality on the torus

    Σ_{e∈E} (n_e·D_e v)² ≥ c ∫ |sym ∇v̂|² ≥ (c/2) ∫ |∇v̂|² ≥ c' Σ_{e∈E} |D_e v|² =: c' <v, Av>.                  (2)

`A` is the graph Laplacian with the value 0 on `D`, the same for each component of `v`. In `U_e = p_e²/2` one has `|p_e' - n_e| ≤ Cc_0/log 2r`, `|p_e''| ≤ Cν` with `p_e'' = 0` beyond `2L`, so

    |U_e'' - n_e⊗n_e| ≤ Cc_0/log 2r,     |U_e'''| ≲ ν,     |U_e''''| ≲ ν².                                      (3)

The same bounds hold, with one more factor `β` for each derivative, when `U_e` is differentiated once or twice in the direction of a change of the bond vector `(1+s_e)n_e` by `β`; for derivatives in `z` of order 2 to 4. (The largest term is `ν^{-1}β·p'' ≤ Cβ`.) For small `c_0` and `c_1`, with the mass term `(s/2)|v|²`,

    c(A+s) ≤ Hess H ≤ C(A+s)      at every `v`.                                                               (4)

**Rotations.** Let `d_i` be large. All particles in the ball `B(i, d_i/2)` are free. This ball is simply connected and embedded in the torus, so by following chains of particles one gets a map of it into `ℝ³` which is affine on cells and takes particles to points of `Λ` and bonds to bonds. Its gradient is within `Cη` of the rotations, if the orientation is chosen well. By the rigidity theorem of G. Friesecke, R. D. James and S. Müller (Comm. Pure Appl. Math. 55, 2002, 1461-1506; for small strains already F. John) on balls of radius `1, 2, 4, ...` the nearest rotations of two concentric balls of neighbouring sizes differ by at most `Cη`. So in the whole ball the gradient is within `Cη log 2r ≤ Cc_1/log 2r` of one rotation. In particular the map is injective, and **the crystal in the ball is a piece of `Λ`**; distances in `Λ` and in the torus agree up to a factor near 1. We use the points of `Λ` as names.

For a particle `x` in the ball let `R(x)` be the rotation in the polar decomposition of the linear map that fits the cells around `x` best (least squares), as a map from `Λ` to the torus. Then `W_i(x) = log( R(i)^T R(x) )` is a skew matrix with `|W_i(x)| ≤ Cc_1/log 2r`, and exactly

    W_i(x) = - W_x(i).                                                                                        (5)

Cells are rigid to first order, and neighbouring cells have a common face. So the map from the shapes of the cells around a bond, up to motions, to the lengths of their bonds is an immersion near the regular shape, and has a smooth left inverse: the shape is a smooth function of the lengths. For a bond `a = (x,y)` let `str_a` be the largest `|s_e - σ|` for bonds `e` of these cells, and `W̄_a = (W_i(x)+W_i(y))/2`. Then `|W_i(x) - W_i(y)| ≤ C str_a`, and the bond vector is

    (1+s_a) n_a = R(i) e^{W̄_a} [ (1+σ)a° + y_a ],     y_a = Σ_{e near a} Y(a,e)(s_e - σ) + O(β_a²),              (6)

with `a°` the unit vector of the bond in `Λ`, `β_a = C(|W_i(x)| + |W_i(y)| + str_a)`, and a linear map `Y` that respects all symmetries of `Λ`. (It is unique up to combinations that vanish for true crystals to first order; take the mean over the symmetries.) Adding up along straight chains from `i`, for `q = 1, 2` and `p ≥ 1`

    Σ_{|x-i|≤p} |W_i(x)|^q ≤ C p^{q+2} Σ_{|e-i|≤2p} |s_e - σ|^q (1+|e-i|)^{-2}.                                (7)

## 2. The path

Let `H_s(v) = Σ_{e∈E} U_e(D_e v) + (s/2)|v|² + l_s·v`, with `l_s` such that `E_s v = 0`, and `Z_s` its integral. As `E_s v = 0`, `d/ds log Z_s = -(1/2)Σ_i Var_s(v_i)`, where `Var_s(v_i) = E_s|v_i|²`. For `s → ∞` the integral is `exp(-Σ_e U_e(0)) (2π/s)^{3|V|/2}` up to a factor that tends to 1, and `U_e(0) = (κ/2)s_e²`. The same holds for the perfect crystal with bonds of length `1+σ`; there `l_s = 0`, we write `Var°_s`, and there are six bonds for each particle. (Where Section 5 uses a large torus of labels for it, `s ≥ r^{-2}`, and the two variances differ by at most `r^{-50}`.) With `Δ_i(s) = Var_s(v_i) - Var°_s` and `|E| ≥ 6|V|`,

    log Z(M) - f_∞(σ)|V| ≤ - (κ/2)Σ_e (s_e-σ)² - κσ Σ_e (s_e-σ) + (1/2)∫_0^∞ Σ_i Δ_i(s) ds.                      (8)

Since `f_∞(σ) ≤ f`, the claim follows for small `θ` from

    (1/2) ∫_0^∞ Σ_i Δ_i(s) ds ≤ κσ Σ_e (s_e-σ) + C(log 2r)^C ( Σ_e (s_e-σ)² + |D| ).                             (9)

From (4), `(CA+s)^{-1} ≤ Cov_s(v) ≤ (cA+s)^{-1}` (Cramér-Rao and Brascamp-Lieb). So `|Δ_i(s)| ≤ C min(1, s^{-2})`.

**Near and far.** Let `ρ = max(1, s^{-1/2})` and `R_s = C_2 ρ log 2r`. Take a smooth function `w` with `w = 0` on `[0,1]`, `w = 1` on `[2,∞)` and

    ∫_0^2 (1 - w(u)) u du = 0,

and let `w_s(i) = w(d_i/R_s)`. Then `Φ_i(s) = ∫_0^s (1-w_{s'}(i)) ds'` satisfies for `s ≤ 1`: `|Φ_i(s)| ≤ Cs`, and `Φ_i(s) = 0` if `d_i ≥ 2R_s`. Integrate by parts on `[0,1]`:

    ∫_0^∞ Δ_i ds = ∫_0^∞ w_s(i)Δ_i ds - ∫_0^1 Φ_i(s)Δ_i'(s) ds + Φ_i(1)Δ_i(1) + (1-w_1(i)) ∫_1^∞ Δ_i ds.        (10)

The last two terms vanish for `d_i ≥ 2R_1`, so by (1) their sum over `i` is `≲ |D|`.

## 3. Near the defects

**`∫_0^1 |Σ_i Φ_i(s)Δ_i'(s)| ds ≲ |D|`.** Here no comparison is needed: `M` and the perfect crystal are bounded separately.

*Heat kernel.* `e^{-tA}(x,x) ≤ C(t^{-3/2} + r^{-3}e^{-ct/r³})` for every `x`. Indeed `v̂` satisfies Nash's inequality on the torus, and `e^{-tA}` contracts `ℓ¹`; this gives `t^{-3/2} + r^{-3}`. And `A ≥ cr^{-3}`: `v̂` is 0 at a particle of `D` and its gradient is constant on pieces of volume `≥ c`, so its mean over the unit ball there is at most `C|∇v̂|_{L²}`; by Poincaré's inequality on balls of radius `1, 2, 4, ...` this holds for the mean over the torus as well, and so `|v̂|²_{L²} ≤ C(r²+r³)|∇v̂|²_{L²}`. Hence with `K = (cA+s)^{-1}`, for every set `n` of particles,

    tr(1_n K² 1_n) = 3 Σ_{x∈n} ∫_0^∞ t e^{-ts} e^{-ctA}(x,x) dt ≤ C|n| ( s^{-1/2} + r^{-3}(s + cr^{-3})^{-2} ).     (11)

*The perfect crystal.* All its particles are alike, so `d/ds Var°_s` is `-(1/2)Var(|v|²)` per particle, at most `2 tr K²` per particle in absolute value, at most `Cs^{-1/2}`.

*The crystal `M`.* Let `F = Σ_i Φ_i|v_i|²`. It lives on `n = {d_i < 2R_s}`. As `l_s` depends on `s`,

    Σ_i Φ_i d/ds Var_s(v_i) = -Cov( F, J ),   J = (1/2)|v|² + l_s'·v,      Cov(v, J) = 0,

the last because `E_s v = 0` for all `s`. So `J` is `(1/2)|v|²` minus its projection on the linear functions, and in the covariance one may replace every function `X` by `X^⊥ = X - ` its projection on the linear functions. Write `|v|² = |1_{n'}v|² + |1_{f}v|²` with `n' = {d_i ≤ 3R_s}` and `f` the rest.

* `|Cov(F^⊥, (|1_{n'}v|²)^⊥)|² ≤ Var(F) Var(|1_{n'}v|²)`. By Brascamp-Lieb `Var(|1_{n'}v|²) ≤ 4E<1_{n'}v, K1_{n'}v> ≤ 4tr(1_{n'}K1_{n'}K)`, and `F` has the same bound times `Cs²`. (`Φ_i` may be negative for some `i`. This does no harm, as `tr(ΦKΦK) = Σ_{i,j}Φ_iΦ_j|K_{ij}|² ≤ Cs² tr(1_nK1_nK)`.) So this part is at most `C s tr(1_{n'}K²)`.
* `|Cov(F^⊥, (|1_f v|²)^⊥)| ≤ r^{-50}`. See below. (If `3R_s ≥ 1 + r`, then `f` is empty.)

By (11), and as `|n'| ≤ C min(|D|R_s³, r³)`, both parts together are integrable: `∫_0^1 s|n'|s^{-1/2}ds ≲ |D|∫_1^r dρ/ρ + ∫_r^∞ r³ρ^{-4}dρ`, and `∫_0^1 s(s+cr^{-3})^{-2}ds ≤ C log 2r`. The bound for the perfect crystal is the first of these integrals.

*The far part.* We use the operators `L`, `S = (L+Hess)^{-1}` of the tool page, with `Cov(X,Y) = E<∇X, S∇Y>`. Let `𝔼` be the projection of fields onto those that do not depend on `v`, so `Γ = 𝔼S𝔼 = Cov(v)`, and with `(Φv)_i = Φ_iv_i`

    Cov(F^⊥, (|1_fv|²)^⊥) = 4( E<Φv, S1_fv> - <𝔼SΦv, Γ^{-1}𝔼S1_fv> ).

Let `φ(x) = c_3ρ^{-1}min(dist(x,n), R_s)`; so `φ = 0` on `n` and `φ = c_3C_2 log 2r` on `f`. By (4) and since `φ` changes by at most `2c_3ρ^{-1}` along a bond, `T_± = e^{±φ}(L+Hess)e^{∓φ}` satisfies, for small `c_3` and with `P = L+A+s`,

    Re<X, T_±X> ≥ c<X,PX>,      |<X,T_±Y>| ≤ C<X,PX>^{1/2}<Y,PY>^{1/2}.

So `T_±^{-1} = P^{-1/2}B_±P^{-1/2}` with `|B_±| ≤ C` and `Re B_± ≥ c`. `𝔼` commutes with `P`, and `L𝔼 = 0`. Hence `e^{±φ}Γe^{∓φ} = 𝔼T_±^{-1}𝔼 = (A+s)^{-1/2}(𝔼B_±𝔼)(A+s)^{-1/2}`, and `𝔼B_±𝔼`, on constant fields, has an inverse bounded by `C`. So `e^{±φ}Γ^{-1}e^{∓φ}` is bounded by `C`. Now move `e^{-φ}` onto `1_fv`: with `Φv = e^{φ}Φv`,

    E<Φv, S1_fv> = e^{-c_3C_2log 2r} E<Φv, T_-^{-1}1_fv>,
    <𝔼SΦv, Γ^{-1}𝔼S1_fv> = e^{-c_3C_2log 2r} < 𝔼T_+^{-1}Φv, (e^{-φ}Γ^{-1}e^{φ}) 𝔼T_-^{-1}1_fv >.

The rest is at most a power of `r`: `f` is empty for `s < r^{-2}`, and otherwise `|T_±^{-1}| ≤ C/s ≤ Cr²` and `E|v|² ≤ 3|V|/s`. Take `C_2` large. ∎

## 4. Far from the defects: only the ball around `i` matters

Let `w_s(i) ≠ 0`, so `d_i ≥ R_s`, and `s ≥ r^{-2}`. The ball `B(i,R_s/2)` is a piece of `Λ`. Let `Λ_i` be the crystal on the lattice `Λ` (on a large torus of labels) whose bond vectors are

    R(i) e^{χ_aW̄_a} [ (1+σ)a° + χ_a y_a ],      χ_a = 1 for |a-i| ≤ R_s/4,   χ_a = 0 for |a-i| ≥ R_s/2 - 2,      (12)

`0 ≤ χ_a ≤ 1`, with the springs that belong to these vectors by the formula of the claim, the same `s`, and a linear term that makes the mean of `v` zero. (No placement of particles needs to exist for it; only the springs matter.) By (6) its springs near `i` are those of `M`. **Then the variances of `v_i` in `M` and in `Λ_i` differ by at most `r^{-50}`.**

*Proof.* Write `U_a'(z) = U_a'(0) + U_a''(0)z + N_a(z)`, so `|N_a'| ≤ Cc_0/log 2r =: δ` by (3). In both systems `E∇H = 0` and `Ev = 0`, so the linear term is `-Σ_a <D_a*(U_a'(0) + τ_a), v>` with

    τ_a = E N_a(D_a v).                                                                                        (13)

So inside `B = B(i,R_s/4)` the two systems have the same energy, except that `τ` may differ. Let `∂` be the sites of `B` with a neighbour outside, and `ψ(x) = c_3ρ^{-1}dist(x,∂)`. Take the values `ϕ` on `∂` from `M`, and independently the values `ϕ'` from `Λ_i`. Move from `(ϕ,τ)` to `(ϕ',τ')` on a straight line, and let `E_t` be the mean inside, given these data, in the variable `ṽ = v - ` (the extension of the values on `∂` by 0). The derivative of the energy in `t` has the gradient `D*Q`, with `Q_a = (τ-τ')_a` plus a term of size `C|ϕ-ϕ'|` on the bonds at `∂`. For numbers `y_a`,

    | d/dt Σ_a e^{ψ(a)} y_a E_tN_a(D_av) | ≤ |E_t<D*(N'ye^{ψ}), S D*Q>| + C|y||ϕ-ϕ'| ≤ Cδ|y||e^{ψ}Q| + C|y||ϕ-ϕ'|,

because `e^{ψ}DSD*e^{-ψ}` is bounded, as in section 3; the inside of `B` with values 0 on `∂` satisfies (4). Take the mean over `ϕ, ϕ'`. For small `c_0` this gives `|e^{ψ}(τ-τ')| ≤ r^C`, in `ℓ²`. In the same way `|d/dt E_t|v_i|²| = |2E_t<v_i1_i, SD*Q>| ≤ C r^C e^{-ψ(i)}`, and `ψ(i) ≥ c C_2 log 2r`. ∎

## 5. Expansion around the perfect crystal turned like `i`

For `0 ≤ u ≤ 1` let `Λ_i^u` have the bond vectors `R(i)e^{uχ_aW̄_a}[(1+σ)a° + uχ_ay_a]`, and again `E_uv = 0`. For `u = 0` this is the perfect crystal, turned by `R(i)`; for `u = 1` it is `Λ_i`. Let `N_a^u` and `τ_a^u` be as in (13). The system is that of the springs

    U_a^u(z) - (U_a^u)'(0)·z - τ_a^u·z,                                                                       (14)

without any further linear term. We apply the tools to these. By (3), and with `β_a` as in (6), set to 0 for `|a-i| > R_s/2`, their first derivative in `u` has the bounds `β_a, νβ_a, ν²β_a` for the derivatives in `z` of order 2 to 4 (up to a constant in `β`), their second one has `α_a = Cβ_a²`. What is left are `∂_uτ` and `∂_u²τ`. Both are finite: the torus of labels is finite, and the linear term is a smooth function of `u`, since `Cov(v)` is invertible. So the two inequalities below may be solved for them, first the one for `∂_uτ`, then the other. Let `γ = kβ`. By Tool 4 for `N_a^u`,

    |∂_uτ| ≲ ν( β + k(β + |∂_uτ|) ),      |∂_u²τ| ≲ ν( k(β²+γ²) + k(β²+|∂_u²τ|) ).

`ν(log 2r)^C` is small, for small `θ`. So `|∂_uτ| ≲ ν(β+γ)` and `|∂_u²τ| ≲ νk(β²+γ²)`. By Tools 1 and 2, and with `γ² ≲ k(β²)`, `Σ_a g_3(a)²k(a,b) ≲ g_3(b)²`,

    Δ_i(s) = 𝓛_i + O( min(1,s^{-2}) 𝓡_i (log 2r)^C ) + O(r^{-50}),
    𝓡_i = Σ_a ( h_a^{-4} + νh_a^{-3} ) e^{-ch_a/ρ} β_a²,      h_a = 1+|a-i|,                                   (15)

where `𝓛_i` is the derivative of the variance at `u = 0`. It is linear in the numbers `(χ_aW̄_a, χ_ay_a)`, and by Tool 1

    |𝓛_i| ≲ min(1,s^{-2}) Σ_a ( h_a^{-4} + νh_a^{-3} ) e^{-ch_a/ρ} ( |W̄_a| + |y_a| ).                            (16)

So the part of `y_a` that is not linear in the lengths belongs to `𝓡_i`, and in `𝓛_i` only bonds with `|a-i| ≤ R_s/4` have to be kept, at the cost of `r^{-50}`; there `χ_a = 1`. The errors `r^{-50}` are also at most `Cs^{-2}`, as `Δ_i` is, so after the sum over `i` and the integral over `s` they are bounded by a constant. (Replace `min(r^{-50},Cs^{-2})` by `Cr^{-12}s^{-3/2}`.)

**The second order.** For bonds at distance about `p` from `i`, (7) with `q = 2` gives `Σ_a β_a² ≤ Cp⁴Σ_{|e-i|≤3p}(s_e-σ)²(1+|e-i|)^{-2}`. The sum over `i` of the last factor is at most `Cp`. So

    Σ_i |w_s(i)| 𝓡_i ≲ Σ_{p=1,2,4,...} ( p + νp² ) e^{-cp/ρ} Σ_e (s_e-σ)² ≲ ( ρ + νρ² ) Σ_e (s_e-σ)²,

and `∫_{r^{-2}}^1 (ρ+νρ²)ds ≲ 1`. The integral over `s ≥ 1` converges. So the second order is `≲ Σ_e(s_e-σ)²`.

## 6. The first order: lengths

`𝓛_i` is the sum of a part from the lengths, `Σ_e ℓ_s(e-i)(s_e-σ)`, and a part from the turnings, `Σ_x k_s(x-i)[W_i(x)]`. By (16) `|ℓ_s| ≲ min(1,s^{-2})(h^{-4}+νh^{-3})e^{-ch/ρ}`, so `Σ_i|ℓ_s(e-i)| ≲ min(1,s^{-2})`. Every two bonds of `Λ` are equivalent under its symmetries. So `γ_s = Σ_iℓ_s(e-i)` does not depend on `e`.

**The choice of `σ`:**  `2κσ = ∫_{r^{-2}}^∞ γ_s ds`. The right side depends continuously on `σ` and is `≲ 1`, so there is a solution with `|σ| ≲ 1/κ`.

The lengths contribute `(1/2)Σ_e(s_e-σ)Γ_e` to (9), with `Γ_e = ∫Σ_iw_s(i)ℓ_s(e-i)ds`. If `w_s(i) ≠ 1` for some `i` with `|e-i| ≤ R_s/4`, then `d_e ≤ 3R_s`, so `s ≲ d_e^{-2}` or `d_e ≲ 1`. Hence `|Γ_e - 2κσ| ≲ d_e^{-2}`, and

    | (1/2)Σ_e(s_e-σ)Γ_e - κσΣ_e(s_e-σ) | ≲ Σ_e|s_e-σ|d_e^{-2} ≤ Σ_e(s_e-σ)² + Σ_ed_e^{-4} ≲ Σ_e(s_e-σ)² + |D|.

This is where the energy and the entropy cancel. (`σ` is the spacing at which the free energy is stationary, up to a small error from `s < r^{-2}`. The proof does not use this.)

## 7. The first order: turnings

**Pairs cancel.** The inversion of `Λ` maps the perfect crystal to itself and does not change skew matrices. So `k_s(-x) = k_s(x)`. `k_s` is written in the axes of `Λ`. It is the same for all `i`, and it is unchanged by the rotations that map `Λ` to itself. So the names in the balls around `i` and around `x` can be chosen so that they agree. With (5), up to `r^{-50}` from pairs with `|x-i| > R_s/4`,

    Σ_i w_s(i) Σ_x k_s(x-i)[W_i(x)] = (1/2) Σ_i Σ_x k_s(x-i)[ (w_s(i)-w_s(x)) W_i(x) ].                         (17)

**Turning identity.** Let `W(x)` be any field of skew matrices on `Λ`, 0 for all but finitely many `x`. Put `R(i) = 1`, and let `H` be the energy of the perfect crystal at the parameter `s`. Subtract from its springs the linear terms `EU_a'(D_av)·z`; their sum over the bonds is 0, since `EU_a'(D_av)` is the same for all bonds of one direction. So `H` does not change, and now `EU_a'(D_av) = 0`. If the bond vector of `a` turns by `uW̄_a`, its spring becomes `U_a(e^{-uW̄_a}z)`. So the derivative of the energy is `G_W = -Σ_aU_a'(D_av)·W̄_aD_av`, up to a linear function of `v`. Consider the vector field `X_x(v) = W(x)v_x` on the space of all `v`. It has no divergence and leaves every `|v_x|²` unchanged. Since `D_a(Wv) = W̄_aD_av + (D_aW)v̄_a`,

    XH = - G_W + G',      G' = Σ_a U_a'(D_av)·(D_aW)v̄_a.

Integration by parts gives `E[Y·XH] = E[XY]` for every function `Y`. For `Y = 1` and `Y = |v_i|²` this is 0, and for `Y = v_y` it is `W(y)E v_y = 0`. So `XH` is uncorrelated with `|v_i|²` and with all linear functions. The linear part of the change is determined by the condition that `v` keeps the mean 0, that is, that the change is uncorrelated with `v`. Hence, with the vector `j` for which `Cov(v, G'-j·v) = 0`,

    Σ_x k_s(x-i)[W(x)] = - Cov( |v_i|², G' - j·v ),

and by Tool 3

    | Σ_x k_s(x-i)[W(x)] | ≲ min(1,s^{-2}) Σ_a h_a^{-3}e^{-ch_a/ρ} |D_aW|.                                       (18)

**The border.** In (17), for fixed `i`, use (18) for `W(x) = (w_s(i)-w_s(x))W_i(x)`, cut off beyond `|x-i| = R_s/4`. Since `|w_s(x)-w_s(y)| ≤ C|x-y|/R_s`,

    |D_aW| ≤ (C/R_s)( |W_i(a)| + h_a str_a ),

and `W = 0` unless `R_s/2 ≤ d_i ≤ 3R_s`. By (7) with `q = 1`, for each `p = 1,2,4,...` the bonds with `h_a ~ p` give at most `(C/ρ)Σ_{|e-i|≤3p}|s_e-σ|(1+|e-i|)^{-2}`. Sum over `i`: `Σ_i(1+|e-i|)^{-2}e^{-c|e-i|/ρ} ≤ Cρ`. So (17) is `≲ min(1,s^{-2}) Σ' |s_e-σ|`, with the sum over bonds with `R_s/4 ≤ d_e ≤ 4R_s`. For a given `e` the integral over these `s` is `≲ d_e^{-2}`. As in section 6, the turnings contribute `≲ Σ_e(s_e-σ)² + |D|`.

This proves (9), and with it the first part of the claim. ∎

## 8. All positions at once

*At most 24 classes.* The same graph may belong to crystals that are turned against each other as a whole. For instance, a perfect crystal that fits the torus can be turned by a quarter turn around one fixed particle. So `𝒢` is divided first.

For `x, x'` in `𝒢` let `F = F_{x,x'}` be the map of the torus that takes the cells of `x` with a free vertex to those of `x'`, affine on tetrahedra and on the eight parts of each octahedron, and that is the identity outside these cells. A face at the border of `K` has all its vertices in `D`, so `F` is continuous. Its gradient is everywhere within `Cη'` of the rotations, since the orientations agree. On the periods of the torus `F` acts by an integer matrix `Q`, and `Q` is the mean of `∇F` over a cube of side `r`. By the rigidity theorem `Q` is within `Cη'` of a rotation. So the integer matrix `QᵀQ` is near 1, hence equal to 1, and `Q` is one of the 24 rotations of the cube. The determinant of `∇F` is positive everywhere, and `F` has degree `det Q = 1`. So `F` is one-to-one up to measure 0, and as it is the identity outside the cells of `x`, it takes them onto the cells of `x'`: both fill the same part of the torus. Hence `F_{x,x''} = F_{x',x''}∘F_{x,x'}`, and these matrices multiply. So "`Q = 1`" is an equivalence relation on `𝒢`, with at most 24 classes.

*Two elements `x, x'` of one class satisfy `|D_e(x-x')| ≤ Cη' log 2r` for every `e`.* Now `û = F - id` lifts to a periodic function with values in `ℝ³`, and the mean of `∇û` over a cube of side `r` is 0. So by the rigidity theorem the rotation nearest to `∇F` in the mean is within `Cη'` of 1. Go down to cubes of side 1 by halving: the rotations change by at most `Cη'` in each step. On a cube of side 1 the gradient is constant on pieces of volume `≥ c`. So `|∇û| ≤ Cη' log 2r`. In particular `û` varies by less than `r` on the whole torus. Its values on `D` are periods of the torus, so they are all the same, and we take the lift for which they are 0.

*The mean.* Let `𝒢_1` be one of the classes. If it has measure 0, there is nothing to show. Otherwise let `M` be the mean of the probability measure on `𝒢_1` with density in proportion to `exp(-(κ/2)Σ(l_e-1)²)`; the displacements from one element are the functions `û`, so this makes sense on the torus. Let `x` be in `𝒢_1`. The mean of the functions `û` over `𝒢_1` is a function on the torus with gradient at most `Cη'log 2r ≤ Cc_2/log²(2r)`, and it takes the places in `x` to those in `M`. So all distances in `M` and in `x` agree up to a factor within `Cc_2/log²(2r)` of 1, and every bond vector up to such an error. Hence for small `c_2`, `M` with the same `D` is a crystal with defects in the sense of the claim: the particles within 2.9 of a free one in `M` are within 3.1 of it in `x`. And on `𝒢_1` the springs `U_e` around `M` are the true ones. For a vector `l` let

    I(l) = ∫_{M+νv ∈ 𝒢_1} exp( -Σ_eU_e(D_ev) - l·v ) dv.

Here `νv` is the displacement from `M` chosen above, the one that is 0 on `D` and small on every bond, so each element of `𝒢_1` counts once. `log I` is convex, and its gradient at `l = 0` is minus the mean of `v`, which is 0. So `I(0) ≤ I(l)` for every `l`. With the `l` that belongs to `Z(M)`, `I(l) ≤ Z(M)`, because the integrand is positive everywhere. So the part of the left side of the consequence that belongs to `𝒢_1`, which is `I(0)`, is at most `Z(M)`. Use the first part, and add up the classes: as `|D| ≥ 1`, the factor 24 is at most `e^{4|D|}`. ∎
