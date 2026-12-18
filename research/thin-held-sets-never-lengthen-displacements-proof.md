---
rg: 2
id: thin-held-sets-never-lengthen-displacements-proof
kind: route
title: "Go from scale to scale towards the point: a thin part of the held set acts like many small bodies seen from far, each of them shortens the vector in first order, and everything else is of second order"
target: thin-held-sets-never-lengthen-displacements
requires: [held-bodies-shorten-far-displacements, what-can-decide-elastic-boundedness, unbounded-elastic-fields-for-alpha-near-minus-one]
artifacts: []
---

## The reason

Walk from infinity towards the point `z`. At each scale the field is nearly a constant vector `v`, and it meets the part of the held set of this scale. If this part has little capacity, it consists of small bodies that don't feel each other, and `z` is far from each of them, measured by the size of the body. By `held-bodies-shorten-far-displacements` each of them shortens `v`, by an amount proportional to its capacity. The errors are products of two capacities. So if all of them are small, the length can only fall on the way to `z`.

## Notation

`α > α_0 = -(12-4√2)/7` is fixed. `L`, `A(u,v) = ∫ Du:Dv + α div u div v`, `Φ`, `U_S` and `C_S` are as in `unbounded-elastic-fields-for-alpha-near-minus-one-proof`. `C`, `c > 0` depend only on `α` and change from line to line. `cap` and equilibrium charges `μ_T` belong to the Laplacian, `cap T = ∫|∇h_T|^2 = μ_T(T)`, `N` is convolution with `1/(4π|x|)`, `h_T = Nμ_T`.

A *force* `F` on a compact set `T` is a vector distribution of finite energy `‖F‖^2 = A(Φ*F,Φ*F) = <F,Φ*F>` with support in `T`. We have `<F,φ> = A(Φ*F,φ)`, and this doesn't change if `φ` is changed outside `T`. `F_T[p]` is the force on `T` for which `Φ*F = p` on `T`; so `F_T[v]` has the total `C_T v` for a constant vector `v`. `Φ*F_T[p]` has the least energy among the fields that are `p` on `T`. All sets may be assumed to have smooth boundaries, by a limit from outside: the rings below are closed, so the capacities of slightly larger sets converge, and one uses the statements for smooth sets with `2ε` in place of `ε`.

**Theorem 1.** *There is an `ε > 0`, depending on `α` only, with the following property. Let `S` be compact, `z` not in `S`, and `cap(S ∩ {2^k <= |x-z| <= 2^{k+1}}) <= ε2^k` for all integers `k`. Then `|U_S(z)e| <= |e|` for every `e`.*

## 1. Three lemmas on thin sets

In this section `T` is a compact set in `{1/8 <= |x| <= 16}` with `cap T <= δ <= 1`, and `B` is the ball of radius 2000 round 0.

**Lemma 1.** *Let `F` be a force on `T`. Then*
(a) `|<F,φ>| <= C√δ ‖F‖ (sup_B|φ| + √δ sup_B|Dφ|)` *for `φ` in `C^1(B)`;*
(b) `‖Φ*F‖_{L^2(B)} <= C√δ ‖F‖`.
*In particular `‖F_T[v]‖^2 <= Cδ|v|^2` and `‖Φ*F_T[v]‖_{L^2(B)} <= Cδ|v|`.*

*Proof.* Let `h = h_T`. `∫_B h^2 = ∫N(1_B h)dμ_T <= Cδ‖h‖_{L^2(B)}`, so `‖h‖_{L^2(B)} <= Cδ`. Let `κ` be a cut-off, 1 near `T` and 0 outside `B`. Then `<F,φ> = A(Φ*F,κhφ)`, and the energy of `κhφ` is at most `C∫_B φ^2(|∇h|^2+h^2) + h^2|Dφ|^2`. This gives (a). For (b) let `φ = Φ*g` with `g` in `L^2(B)`. Then `sup_B|φ|` and `‖Dφ‖_{L^6}` are at most `C‖g‖_2`, and `∫_B h^2|Dφ|^2 <= ‖h‖_{L^3(B)}^2‖Dφ‖_6^2 <= Cδ^{4/3}‖g‖_2^2`, because `h <= 1`. So `|∫(Φ*F)·g| = |<F,φ>| <= C√δ‖F‖‖g‖_2`. The last line: `κhv` is a competitor with energy `Cδ|v|^2`. ∎

**Lemma 2.** *Let `0 <= χ <= 1` be a fixed smooth function with support in `{1/8 <= |x| <= 16}`. There is a `c_1 > 0`, and for each `σ > 0` there is a `δ_0 > 0`, such that for `cap T = δ <= δ_0`*

`v·∫Φ(y)χ(y) dF_T[v](y) >= (c_1∫χ dμ_T - σδ)|v|^2`.

*Proof.* Let `|v| = 1`, `F = F_T[v]`, `w = Φ*F`. Let `τ, θ` be small numbers, fixed at the end. `C'` may depend on them.

*Cutting.* Divide space into cubes with side `τ`, and let `P` be the set of all points at distance at most `θτ` from a wall. The mean of `∫_P|Dw|^2 + μ_T(P)` over all translations of the cubes is at most `Cθδ`, so we may choose one for which this holds. Let `ζ` be smooth, `0 <= ζ <= 1`, with support in `B ∩ P`, and 1 at those points of a neighbourhood of `T` whose distance from the walls is at most `θτ/2`. Let `T'` be the part of `T` at distance at least `θτ/2` from the walls, and `T_i` its part in the cube `i`, `δ_i = cap T_i`. For a field `φ`, `<ζF,φ> = A(w,ζφ)`. The terms in which `ζ` is differentiated are integrated by parts, so that `w` stands there without derivative. By Lemma 1 (b), and as `‖φ‖_{L^2(B)} <= C‖Dφ‖_2`, `|<ζF,φ>| <= C(√(θδ) + C'δ)‖Dφ‖_2`, hence

`‖ζF‖^2 <= C(θ + C'δ)δ`.

*Leaving out the walls costs little.* Let `F' = F_{T'}[v]`. As `F - ζF` is a force on `T'`,
`‖F'‖^2 >= 2<F-ζF,v> - ‖F-ζF‖^2 = ‖F‖^2 - ‖ζF‖^2`; here we used `<ζF,Φ*F> = <ζF,v>`. And `‖F-F'‖^2 = ‖F‖^2 - ‖F'‖^2`, since `Φ*F = v` on `T'`. So `‖F-F'‖ <= ‖ζF‖`, and by Lemma 1 the integral in question changes by at most `C(√θ + C'√δ)δ` if `F` is replaced by `F'`.

*The pieces don't feel each other.* Let `F_i'` be the part of `F'` on `T_i`, and `p_i = Φ*(F'-F_i')`. The distance of two pieces is at least `θτ`, so `‖F_i'‖ <= C'‖F'‖ <= C'√δ`, and by Lemma 1 (a) `|p_i| + |Dp_i| <= C'δ` near `T_i`. As `F_i' = F_{T_i}[v] - F_{T_i}[p_i]`, and there are at most `C'` pieces, the integral changes by at most `C'δ^2` if `F'` is replaced by the sum of all `F_{T_i}[v]`. In the same way the potential of `Σμ_{T_i}` is at most `1 + C'δ` on `T'`, so `Σδ_i <= (1+C'δ)δ`.

*One piece.* Let `y_i` be a point of the cube `i`. By Lemma 1, with `δ_i` for `cap T_i` and with `Φχ - (Φχ)(y_i)`, cut off outside the double cube, for `φ`, the integral for the piece `i` is `(Φχ)(y_i)C_{T_i}v` up to `Cδ_i(τ + √δ)`.

*Each piece shortens.* There is a `c_1 > 0` with

`v·Φ(y)C_{T_i}v >= c_1 cap T_i` for `1/8 <= |y| <= 16`.    (1)

For `v·ΦC v = Φv·Cv`, and `Φ(y)` and `C_{T_i}` turn `v` by angles whose sum stays below a bound less than `90°`. For `α > 0` this is in the proof of Theorem 2 of `held-bodies-shorten-far-displacements-proof`: the sines are at most `1/3` and `3/5`. For `α_0 < α <= 0` both matrices have eigenvalues with a quotient of at most `κ = (α+2)/(2α+2) < 3+2√2`, by the Lemma in `what-can-decide-elastic-boundedness-proof`, so both angles are at most `arctan((κ-1)/(2√κ)) < 45°`. And `|C_{T_i}v| >= c cap T_i` by the same pages.

*Sum.* `δ_i >= μ_T(T_i)`, because the potential of the part of `μ_T` on `T_i` is at most 1. So `Σχ(y_i)δ_i >= ∫χdμ_T - Cτδ - μ_T(P) >= ∫χdμ_T - C(τ+θ)δ`. All together the left side is at least `c_1∫χdμ_T - C(τ + √θ)δ - C'√δ δ`. Choose first `τ` and `θ`, then `δ_0`. ∎

**Lemma 3.** *Let `A ⊂ A''` be the rings `{1/4 <= |x| <= 8}` and `{1/8 < |x| < 16}`. Let `S` be a compact set, `cap(S ∩ closure of A'') <= δ <= 1`, and let `d` in `H^1(A'')` be 0 on `S`, with `Ld = 0` in `A''\S`. Then `|A(d,φ)| <= Cδ‖d‖_{L^2(A'')}‖φ‖_{C^1}` for `φ` in `C^1` with support in `A`.*

*Proof.* Let `A'` be a smooth ring between `A` and `A''`. By Caccioppoli's inequality, with test field `ζ^2d`, which is 0 on `S`, `‖d‖_{H^1(A')} <= C‖d‖`, where `‖d‖` is the norm in `L^2(A'')`. Let `D` be the solution of `LD = 0` in `A'`, without `S`, with `D = d` on the boundary. Then `‖D‖_{H^1(A')} <= C‖d‖`, and in the inner part of `A'` `D` and its derivatives are at most `C‖d‖`. Let `q = d - D`. It is in `H_0^1(A')`, `Lq = 0` outside `S`, `q = -D` on `S`, `‖Dq‖_2 <= C‖d‖`.

`q` *is small in `L^2`:* for `g` in `L^2(A')` let `Lφ = g`, `φ` in `H_0^1 ∩ H^2(A')`, and let `h` be the potential of `S ∩ closure of A''`. As `hφ = φ` on `S`, `∫q·g = A(q,φ) = A(q,hφ) <= C√δ‖d‖‖g‖`, as in Lemma 1 (b). So `‖q‖_2 <= C√δ‖d‖`.

*Its energy in `A` is small:* `q + hD` is 0 on `S`. With a cut-off `ζ`, 1 on `A` and 0 near the boundary of `A'`, `A(q,ζ^2(q+hD)) = 0`. So `∫ζ^2|Dq|^2 <= C∫|Dζ|^2|q|^2 + C∫|D(ζhD)|^2 <= Cδ‖d‖^2`.

*End:* `A(d,φ) = A(q,φ) = A(q,hφ) <= C√δ‖d‖·√δ‖φ‖_{C^1}`. ∎

## 2. Proof of Theorem 1

Let `z = 0`. Lengths are measured in units of `2^k` when we use Section 1 at the scale `k`.

*Notation.* `R_k = S ∩ {2^k <= |x| <= 2^{k+1}}`, `δ_k = 2^{-k}cap R_k <= ε`, `β_k = 8Σ_{|i|<=4} δ_{k+i} <= 72ε`. Let `ψ` be smooth, 1 on `{1/2 <= |x| <= 4}` and 0 outside `{1/4 <= |x| <= 8}`, `0 <= ψ <= 1`, and `χ_k(x) = ψ(2^{-k}x)/Σ_jψ(2^{-j}x)`. So `Σχ_k = 1`, and `χ_k >= 1/6` on `{2^{k-1} <= |x| <= 2^{k+2}}`. Let `T_k = S ∩ {2^{k-3} <= |x| <= 2^{k+4}}`; then `cap T_k <= β_k2^k`, and `T_k` contains all of `S` that lies in the ring of Step 1.

Let `|e| = 1`, `U = U_Se = e - Φ*F`, `F` the force on `S`. Let

`g_k = ∫Φ(y)χ_k(y) dF(y)`, `v_k = e - Σ_{j>k}g_j`, `f_k = 2^{-k/2}‖χ_kF‖`.

The functions `χ_k(2^kx)` are all the same, so Lemma 2 holds for them with the same constants. `v_k` is the vector that arrives at the scale `k`. `v_{k-1} = v_k - g_k`; for large `k` it is `e`, for `k -> -∞` it is `U(0)`. All sums are finite.

*Step 1: how far the field is from `v_k` at its scale.* Let `W_k = v_k - U = Φ*F - Σ_{j>k}g_j`, and `m_k = 2^{-3k/2}‖W_k‖_{L^2}` on the ring `{2^{k-3} < |x| < 2^{k+4}}`. Then

`m_k <= C Σ_j 2^{-|j-k|} √β_j f_j`.    (2)

For `W_k = Σ_{j>k}(Φ*(χ_jF) - g_j) + Σ_{j<=k}Φ*(χ_jF)`. If `j > k+6`, then `Φ(x-y) - Φ(y)` is of the size `2^{k-2j}` for `|y|` about `2^j`, and Lemma 1 (a) gives `C2^{k-j}√β_jf_j`. If `j < k-6`, `Φ(x-y)` is of the size `2^{-k}`, and we get `C2^{j-k}√β_jf_j`. For the others use Lemma 1 (b), and (a) for `g_j`.

*Step 2:* `f_k <= C√β_k|v_k| + Cm_k`. On `S` we have `W_k = v_k`. The test field `ζ^2(W_k - v_kh_{T_k})` is 0 on `S`, and `LW_k = 0` outside `S`. So Caccioppoli's inequality bounds the energy of `W_k` on the support of `χ_k` by `C2^k(β_k|v_k|^2 + m_k^2)`. And `<χ_kF,φ> = A(W_k,χ_kφ)`.

*Step 3.* By (2) and Step 2 `f_k <= C√β_k|v_k| + C√ε Σ_j2^{-|j-k|}f_j`. For small `ε` this can be iterated, and with (2)

`f_k <= C Σ_j (2/3)^{|j-k|}√β_j|v_j|`,  `m_k <= C√ε Σ_j (3/4)^{|j-k|}√β_j|v_j|`.    (3)

*Step 4: at each scale nearly the answer to a constant vector.* Let `D_kv = ∫Φχ_k dF_{T_k}[v]`. Then

`g_k = D_kv_k + r_k`,  `|r_k| <= Cβ_k(m_k + β_k|v_k|)`,  `|D_kv| <= Cβ_k|v|`.    (4)

For `d = W_k - Φ*F_{T_k}[v_k]` is 0 on the part of `S` in the ring of Step 1, `Ld = F - F_{T_k}[v_k]` there, and `2^{-3k/2}‖d‖_{L^2} <= m_k + Cβ_k|v_k|` by Lemma 1. `r_k = A(d,χ_kΦ)`, column by column, and Lemma 3 gives (4). The last bound is Lemma 1 (a).

*Step 5: the sum.* Let `X = Σ_kβ_k|v_k|^2`. By (3) and Cauchy and Schwarz, with `β_k <= √(72ε)√β_k`, `Σβ_k|v_k|m_k <= CεX` and `Σβ_k^2m_k^2 <= CεX`. So by (4)

`Σ|v_k||r_k| <= CεX`,  `Σ|g_k|^2 <= CεX`.    (5)

From `|v_{k-1}|^2 = |v_k|^2 - 2v_k·g_k + |g_k|^2`, Lemma 2 for `T_k` and (5), for every `σ > 0` and `ε <= ε(σ)`,

`|U(0)|^2 <= 1 - 2c_1Σ_k s_k|v_k|^2 + C(σ + ε)X`,  `s_k = 2^{-k}∫χ_k dμ_{T_k}`.    (6)

*`s_k >= δ_k/12`.* The part of `μ_{T_k}` outside `{2^{k-1} <= |x| <= 2^{k+2}}` has mass at most `β_k2^k` and distance at least `2^{k-1}` from `R_k`, so its potential on `R_k` is at most `Cε <= 1/2`. The rest has potential at least `1/2` on `R_k`, so its mass is at least `(1/2)cap R_k`. There `χ_k >= 1/6`.

*`X <= CΣδ_k|v_k|^2`.* `|v_k|^2 <= 2|v_{k+i}|^2 + 8Σ|g_j|^2` for `|i| <= 4`, the sum over the `j` between them. Multiply by `δ_{k+i}` and add: `X <= CΣδ_k|v_k|^2 + CεΣ|g_j|^2`, and the last term is at most `Cε^2X`.

So `Σs_k|v_k|^2 >= cX`, and (6) becomes `|U(0)|^2 <= 1 - (c - C(σ+ε))X`. Choose `σ`, then `ε`. ∎

## 3. The local form

**Theorem 2.** *There are `ε > 0` and `C`, depending on `α` only, with the following property. Let `S` be compact without 0, `cap(S ∩ {2^k <= |x| <= 2^{k+1}}) <= ε2^k` for all `k <= -1`, and let `u` in `H^1(B_1)` be 0 on `S` with `Lu = 0` in `B_1\S`. Then `|u(0)| <= C‖u‖_{L^2(B_1)}`.*

*Proof.* Let `M = ‖u‖_{L^2(B_1)}`, and `ζ` a cut-off, 1 on `B_{1/2}` and 0 outside `B_{3/4}`. As `A(ζu,ζu) = ∫|u⊗∇ζ|^2 + α(u·∇ζ)^2`, we have `ζu = -Φ*F` with `‖F‖ <= CM`. In `B_{1/2}`, `F` is a force on `S`. Define `χ_k, g_k, v_k, W_k, f_k, m_k` as in Section 2, with `ζu` for `U` and 0 for `e`. Then `v_k` tends to `u(0)` for `k -> -∞`, and `g_j = 0` for `j >= 2`. Let `k_0 = -5`. For `k <= k_0` the ring of Step 1 lies in `B_{1/2}`, and `β_k` contains only `δ_j` with `j <= -1`.

For `k_0 < j <= 1` we have `|g_j| = |A(Φ*F,χ_jΦ)| <= CM`, so `|v_j| <= CM` for all `j >= k_0`. These `j` add to `W_k`, on the ring of Step 1, a part whose norm `2^{-3k/2}‖·‖_{L^2}` is at most `C2^kM`: for `j > k+6` because `Φ(x-y) - Φ(y)` is of the size `2^k` there, and for the others because then `k >= -10`. So for `k <= k_0`

`m_k <= C Σ_{j<=k_0} 2^{-|j-k|}√β_j f_j + C2^kM`.

Step 2 holds for `k <= k_0` as it stands. Step 3 gives (3), with sums over `j <= k_0` and with `C(3/4)^{|k|}M` added on both right sides. Step 4 holds for `k <= k_0`. Let `X = Σ_{k<=k_0}β_k|v_k|^2`. In Step 5 the new terms are `CMΣβ_k|v_k|(3/4)^{|k|} <= CM√(εX) <= CεX + CM^2` and `CΣβ_k^2(3/4)^{2|k|}M^2 <= CM^2`. So (5) holds for the sums over `k <= k_0` with `CεX + CM^2` on the right. Also `X <= CΣ_{k<=k_0}δ_k|v_k|^2 + CM^2`, where the last term takes care of the `j` between `k_0` and `k_0+4`, once `ε` is small. Now add up from `k_0` down:

`|u(0)|^2 <= |v_{k_0}|^2 - (c - C(σ+ε))X + CM^2 <= CM^2`. ∎

By scaling, `|u(z)|^2 <= CR^{-3}∫_{B_R(z)}|u|^2` if all rings round `z` that are smaller than `R` are thin in this sense.

## 4. The limit is exact for thin sets

**Addition.** *For `-1 < α < α_0` and every `ε > 0` there are a compact set `S`, a point `z` outside `S` and a vector `e` with `cap(S ∩ {2^k <= |x-z| <= 2^{k+1}}) <= ε2^k` for all `k` and `|U_S(z)e| > |e|`. And there are a compact set `S` and a point `z` of `S` with the same bound for the capacities for which `U_Se` is unbounded near `z`. Theorem 2 is false for these `α`, however small `ε` is.*

*Proof.* In the proof of Theorem 2 of `unbounded-elastic-fields-for-alpha-near-minus-one-proof` the set is `x_0 + ρK` with a needle `K` and any small `ρ`. Its capacity is at most `Cρ`, and it lies in at most two of the rings. In the proof of Theorem 1 there the set `S_∞` is the union of turned copies `ε_kR_kS` and the point `z`, which has capacity 0. By the choice `ε_{k+1} <= ε_k/4`, each ring meets a bounded number of copies. The same holds for the sets `S_k` at the finite stages. They don't contain 0, `|U_{S_k}(0)e| = |a_k|` tends to infinity, and `U_{S_k}e` stays bounded in `L^2(B_1)`, since all `S_k` lie in `B_1`. This contradicts the estimate in Theorem 2. ∎
