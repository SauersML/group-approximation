---
rg: 2
id: finite-range-exclusion-kpz-limit-from-every-start-proof
kind: route
title: "Proof: the energy carries the limit from corner starts to the full rule, and corners enclose every start because long jumps lose only a logarithm of the order"
target: finite-range-exclusion-has-the-kpz-limit-from-every-start
requires: [finite-range-exclusion-has-the-kpz-limit, reversible-moves-keep-the-limit-from-every-start, long-jumps-keep-the-height-order-up-to-a-logarithm]
---

*17 December 2026, one AI agent, by hand. Readers: see the review pages that name the hash of this file. [FR] is `finite-range-exclusion-has-the-kpz-limit`, [RS] is `reversible-moves-keep-the-limit-from-every-start`, [OL] is `long-jumps-keep-the-height-order-up-to-a-logarithm`; their proof pages are quoted by section. [DZ] is D. Dauvergne, L. Zhang, arXiv:2412.13032v3.*

**What I am least sure of.** Section 1: the rule on the interval, where the perturbation is switched off before the ends, and that all constants there are independent of `N` and `T`. Then the size of the two norms in Section 3.

**The reason in four lines.** The weighted corner measure of [RS] is uniform on every inner piece with given ends, as equilibrium is. So the three steps of [FR] work for it: comparison without error, order for a small perturbation, and a contraction for complex parameters. The measure is not kept but multiplied by `e^(λt)`; this factor is balanced exactly by the weight of the heights at time `T`. So corner starts have the limit for the full rule, and then every start is enclosed between two corners, up to a logarithm.

## 1. The rule on the interval

Let `R = L + V` be a rule with (V1) to (V3) of [FR], Section 1, with windows `W_x = {x+1, ..., x+m}`, and `B_x` the strong move there. By [FR], Section 6, the exclusion process with rates `p(v)/d` is of this form.

Take from [RS], Section 1: the interval `I = {-N, ..., N}`, `a = a'T^(-1/3)`, `b = b'T^(-1/3)`, `θ = a - b ≠ 0`, the corner law `P`, the measure `ν = sum over u in 2Z of e^(-θu) (law of h+u under P)`, `λ = (tanh a - tanh b)/2`, `v = 1/2`. Write `L_I` for the rule called `L` there, with its moves at the two ends. Constants `C, ε` do not depend on `N, T`. Let `|·|` be the norm and `⟨·,·⟩` the product of `L^2(ν)`, and `D(G) = sum over inner y of ∫ |D_y G|^2 dν`.

By (1.1) of [RS] `ν` is uniform on the paths in a window of inner sites, given the surroundings. So Lemmas 1 and 2 and (2.1) of [FR] hold for `ν` as they stand, `V_x` and `B_x` keep `ν`, and the adjoint of `V_x` is the transposed matrix.

**The rule.** Let `n_2` be as in (V3), `n_3 = 2n_2 + 4m`. Let `χ_x = 1` for `|x| <= N/4` and 0 otherwise, `τ_x = 1` for `N/4 - n_3 <= |x| <= N/4 + n_3` and 0 otherwise. Let `N` be so large that `N/4 > n_3`. With a constant `K_1` put, for complex `k` and real `s`,

    R_(k,s) = L_I + sum_x (1 - k + s + K_1 k τ_x) B_x + k sum_x χ_x V_x,        R_k = R_(k,0),

sums over the windows in `[-N/2, N/2]`. For `N -> infinity` this is `L + (1-k+s)B + kV`, and `R` for `k = 1`, `s = 0`. The perturbation is switched off at `±N/4`, and there an extra strong move keeps all rates nonnegative. Choose `K_1` such that `K_1 B_x(w,w') >= 2m max |V_x|` for all `w ≠ w'` in one class.

**(a)** *For `k` in `[0,1]`, `R_k` is a Markov generator.* `R_k = (1-k)(L_I + B) + k R'` with `R' = L_I + sum_x (K_1 τ_x B_x + χ_x V_x)`. Take a move `h -> h'` of `R'`. At most `m` windows contain all its changed sites. If all of them have `χ_x = 1`, its rate is at least the rate in `R`. If some have `χ_x = 1` and some not, those with `χ_x = 1` have `τ_x = 1`, and `K_1 B_x` outweighs all entries of `V`. If none has, only `L_I` and `B` are left.

**(b)** *There is `ε_2 > 0` with `Re ⟨G, R_k G⟩ <= (λ/2)|G|^2 - ε_2 D(G)` for all `k` in `[0,1]`.* By (1.2) of [RS] `∫ L_I |G|^2 dν = λ |G|^2`, and `L_I |G|^2 = 2 Re( conj(G) L_I G ) + Γ(G)`, where `Γ(G)(h)` is the sum over the moves `h -> h'` of the rate times `|G(h') - G(h)|^2`. So `-Re ⟨G, L_I G⟩ = -(λ/2)|G|^2 + (1/2) ∫ Γ(G) dν`. Under `ν` minima and maxima contribute equally, so `∫ Γ(G) dν >= D(G)/2`: apart from the first term, `L_I` counts like flips at half their rate (the moves at the two ends give nonnegative terms, which are left out). As in [FR], Lemma 4, `-Re ⟨G, R'G⟩ + (λ/2)|G|^2` is at least the half sum of `q^s(h,h') |G(h') - G(h)|^2`, with the symmetrised rates `q^s >= 0` of `R'`. It is at least `ε D(G)`:

* flips at `|y| <= N/4 - n_3/2`: the chain of (V3) stays within `n_2` sites of `y`, where all windows have `χ_x = 1`, so `q^s >= r^s >= ε` on it;
* flips at `N/4 - n_3/2 < |y| <= N/4 + n_3/2`: `y` lies in a window with `τ_x = 1`, and there `q^s >= (K_1/2) B_x`;
* flips further out: `L_I` alone, since no window with `χ_x = 1` reaches them.

Each move serves a bounded number of flips. For `L_I + B` the bound is clear.

**(c)** *There is a connected open set `U` in the complex plane that contains `[0,1]` and does not depend on `N, T`, with `Re ⟨G, R_k G⟩ <= (λ/2)|G|^2` for `k` in `U`.* For `k = κ + z`, `κ` in `[0,1]`, the change is `z ⟨G, sum_x( -B_x + K_1 τ_x B_x + χ_x V_x )G⟩`, at most `C|z| D(G)` by Lemma 2 of [FR]. The end moves are not multiplied by `z`. Take the union of the discs of radius `ε_2/C` around the points of `[0,1]`.

For fixed `N` the operators `R_k` are bounded on `L^2(ν)`, since every move changes the weight by a bounded factor. So by (c)

    | e^(tR_k) G | <= e^(λt/2) |G|      for k in U, t >= 0.      (1.1)

## 2. Corners, small `k`

Let `k_0` be as in Lemma 3 of [FR]. There is `k_1 > 0` such that for `0 <= j <= k <= k_1` and `|s| <= C_1 k_1` the rule

    Q(j,s) = L_I + sum_x (1 - k + s + K_1 k τ_x) B_x + j sum_x χ_x V_x

has `1 - k + s >= 1/2` and `j <= k_0/2`. So by Lemma 3 of [FR], which is about one window at a time, and since `L_I` and its adjoint keep order ([RS], Section 1), the semigroups of `Q(j,s)` and of its adjoint in `L^2(ν)` keep order.

Let `J(j,s)` be the quantity of [RS], Section 2, for `Q(j,s)`, with increasing test functions `F` at height 0 and `G` at height `vT`. By Duhamel's formula, for both signs of `θ`,

    ∂_j J = ∫_0^T e^(λ(T-u)) sum_x χ_x ⟨F_(T-u), V_x G_u⟩ du,      ∂_s J = ∫_0^T e^(λ(T-u)) ⟨F_(T-u), B G_u⟩ du <= 0.

By (2.1) of [FR], window by window, `|∂_j J| <= -C_1 ∂_s J`. Hence

    J(0, C_1 k) <= J(k, 0) <= J(0, -C_1 k).      (2.1)

Let `N -> infinity` for fixed `T`. The places with `τ_x = 1` and the ends move away, and the outer terms become the quantities of the rules `L + (1 - k ± C_1 k)B` on `Z`, which have reversible moves that keep order. By [RS], Section 5 and Remark 1, divided by `T^(1/3)` they converge, as `T -> infinity`, to the value `J_oo` of the exclusion process, whatever the coefficient of `B` is. (That `B_x` may stand in the place of the window moves is shown in [FR], Section 1.) So `T^(-1/3) J` converges to `J_oo` for the rule `L + (1-k)B + kV` on `Z` too, for `0 <= k <= k_1`. As in [RS], Section 5, "From test functions to laws" and "Several times", it follows that for these `k`

    φ_T(k) = T^(-1/3) ∫ ν(dh) E[ f(h_0) g_1(h_(t_1T)) ··· g_n(h_(t_nT)) ]      (N -> infinity)

converges to a number `φ_oo` that does not depend on `k`, for all `f, g_i` that are `C^1` with compact support in the rescaled heights at finitely many places, `h_t` centred by `vt`.

## 3. Corners, all `k`

For fixed `N` and complex `k` let `φ_(T,N)(k)` be `T^(-1/3)` times the integral over `ν` of `f · e^(t_1T R_k)( g_1 · e^((t_2-t_1)T R_k)( g_2 ··· g_n ) )`. It is analytic in `k`, and by (1.1)

    |φ_(T,N)(k)| <= T^(-1/3) |f| · e^(λ t_n T/2) · |g_n| · product of the suprema of g_1, ..., g_(n-1),      k in U.

*The two norms.* `f` vanishes unless `|h(y)| <= C T^(1/3)` for some fixed place `y`, `|y| <= C T^(2/3)`. As `ν` gives `h+u` the weight `e^(-θu)`,

    |f|^2 <= C sum over u in 2Z of e^(-θu) P( |h(y)+u| <= CT^(1/3) ) <= C T^(1/3) E_P e^(θ h(y)) <= C T^(1/3),

because `|θ| T^(1/3)` is bounded, and by the line before (1.4) in [RS]. In the same way, with `|h(y) + u - v t_n T| <= C T^(1/3)`,

    |g_n|^2 <= C T^(1/3) e^(-θ v t_n T).

By (1.3) of [RS] `|λ - θv| <= C/T`. So `|f| |g_n| e^(λ t_n T/2) <= C T^(1/3)`, and *`φ_(T,N)` is bounded in `U`, uniformly in `N` and `T`.*

For `k` in `[0,1]` the rule has bounded rates and range, `f` has compact support and `|g_i| <= C`, so `φ_(T,N)(k) -> φ_T(k)` as `N -> infinity`. As in [FR], Section 5, Vitali's theorem is used twice: `φ_T` is analytic in `U` with the same bound; and since `φ_T -> φ_oo` on `[0,k_1]`, it converges to `φ_oo` in all of `U`. At `k = 1` this is the rule `R` on `Z`.

**Proposition.** *Start `R = L + V` on `Z` from `P_(a|b)`, with `a = a'T^(-1/3)`, `b = b'T^(-1/3)`, `a' ≠ b'`. Then the start and the heights at finitely many times `t_iT`, rescaled as in [RS], converge jointly in law, to the same limit as for the exclusion process.*

*Proof.* From `φ_T(1) -> φ_oo` as in [RS], Section 5: take `f = χ(z_0) f~(z_i - z_0)` with a narrow bump `χ`. The limits have total mass 1. ∎

## 4. Every start, for exclusion

Let now `R` be the exclusion process with rates `p(v)/d`, with jumps in both directions or with 1 allowed; its time `tT` is the time `tT/d` for the rates `p(v)`. Follow [RS], Section 6. Order is used there in one way only: a start that lies below another one everywhere has, with the same clocks, lower heights at the points `(X_i, t_i)` at the end. Replace this by [OL], for the rates `p(v)/d` and with `n = T` there (or by [DZ], Lemma 7.9, if 1 is an allowed jump): with probability tending to 1

    h_(t_iT)(x_i) <= g_(t_iT)(x_i) + C log T      for all i, if h_0 <= g_0,      (4.1)

with `C` independent of the starts. In [RS] one of the two starts is the given one, and the other is a corner start under the condition `𝓔`. The condition depends on the corner start only, and the clocks are independent of it; so (4.1) holds given `𝓔` as well. After rescaling the error is at most `C T^(-1/3) log T`, which tends to 0. The laws from the corner start given `𝓔` converge by the Proposition, because the boundary of `𝓔` has probability 0 in the limit. Everything else in [RS], Section 6, is about the start and the limit, not about the rule. This gives the theorem, and random starts as there. ∎

## Remarks

1. Order appears three times, each time in another strength: exact for the comparison rules with small `k`; not at all on the way from small `k` to `k = 1`; up to a logarithm for the enclosure.
2. The limit for corners holds for all rules of [FR]. For fixed starts it is enough that two evolutions `h_0 <= g_0` of the rule can be coupled with `h_t <= g_t + o(t^(1/3))`.
