---
rg: 2
id: elastic-fields-are-bounded-in-arbitrary-domains-proof
kind: route
title: "Test the Lamé system with its fundamental matrix times the solution: everything becomes one quadratic form in the gradient, and it is positive exactly for alpha^4 <= 24 alpha^3 + 96 alpha^2 + 120 alpha + 48"
target: elastic-fields-are-bounded-in-arbitrary-domains
requires: []
artifacts: []
---

## What is Luo and Maz'ya's, and what is added

The weight, the integral with its first evaluation (Lemma 2.1 of the first paper) and the step from a positive integral to bounded solutions in every bounded domain are due to G. Luo and V. Maz'ya ([arXiv:0901.3186](https://arxiv.org/abs/0901.3186), [arXiv:1505.02339](https://arxiv.org/abs/1505.02339)). They prove positivity for `-0.194 < α < 1.524`. Added here: the terms that contain `u` without a derivative are integrated by parts once more, so that one quadratic form in `Du` is left. Then the exact range can be calculated.

## The reason

For the Laplacian, `Δ|u|^2 >= 0` bounds a solution, whatever the domain is. For systems there is no such inequality in general. Maz'ya's substitute is to multiply the equation by `Φ_y u`, where `Φ_y` is the fundamental matrix with pole `y`. The product vanishes on the boundary because `u` does, so the boundary never enters, however rough it is. What comes out is `|u(y)|^2/2` plus an integral of terms in `Du` and `u`. If that integral is not negative, `u(y)` is bounded.

Here all terms that contain `u` itself are removed: they are a divergence away from a 2x2 minor of `Du`. What is left is one quadratic form in `Du` with weight `1/|x-y|`. It is invariant under rotations and dilations, so spherical harmonics and a Fourier transform in `log r` turn it into 2x2 matrices, and one can read off exactly when it is positive.

*Where to look for an error first:* the coefficients in (1.2), then the determinant (2.2), then the limit in step 3 of Theorem 3, on which everything in Section 4 rests.

## Notation

`Lu = -Δu - α ∇ div u` for `u: R^3 -> R^3`, with `α > -1`. `F = Du`, `F_kl = D_l u_k`. We sum over repeated indices. `r = |x|`, `θ = x/r`, and

`Φ(x) = (c/r) ( (α+2) 1 + α θθ^T )`,  `c = 1/(8π(α+1))`,  `Φ_y(x) = Φ(x-y)`.

This is Kelvin's matrix: `LΦ = δ 1`, column by column. It satisfies `D_i Φ_im = -2c x_m/r^3`, since `D_i(1/r) = -x_i/r^3` and `D_i(x_i x_m/r^3) = x_m/r^3`. Its eigenvalues are `(α+2)c/r` (twice) and `2(α+1)c/r`, so

`|Φ(x)| <= c_α/r`,  `c_α = 1/(4π)` for `α >= 0`,  `c_α = (α+2)/(8π(α+1))` for `α < 0`.

At a point `x != 0` split `F` along `θ` and the plane `θ^⊥`:

`F = [[a, p^T], [q, B]]`,  `a = θ·Fθ`,  `p` = tangential part of `F^T θ`,  `q` = tangential part of `Fθ`,  `B` = tangential block, `t = tr B`, `s` and `w` its trace-free symmetric and its antisymmetric part.

Constants `C`, `c_0 > 0` depend on `α` only, unless something else is said.

## 1. The identity

**Theorem 1.** *For every `u` in `C_c^∞(R^3; R^3)`*

`∫ Lu · Φu dx = |u(0)|^2/2 + c ∫ Q(θ, Du) dx/r`,    (1.1)

`Q = 2(α+1)^2 a^2 + (α+1)^2 t^2 + α(3α+2) a t + 2(α+1)|p|^2 + (α+2)|q|^2 + 2α p·q + 2(α+1)|s|^2 + 2|w|^2`.    (1.2)

*Proof.* `Φu` is in `W^{1,1}` with compact support. So

`∫ Lu·Φu = ∫ ( Φ_km F_kl F_ml + α tr F Φ_im F_mi ) + ∫ ( D_lΦ_km F_kl u_m - 2cα div u (x·u)/r^3 )`.    (1.3)

*The second integral.* `Φ` is symmetric, so `D_lΦ_km F_kl u_m = ∇Φ_km·∇(u_k u_m)/2`, with integral `-⟨ΔΦ_km, u_k u_m⟩/2`. By `LΦ = δ1` we have `ΔΦ_km = -δ_km δ + 2cα D_k(x_m/r^3)` as distributions. This gives

`|u(0)|^2/2 + cα ∫ x_m D_k(u_k u_m)/r^3 = |u(0)|^2/2 + cα ∫ ( div u (x·u) + x·(u·∇)u )/r^3`.

With the other term the second integral of (1.3) is `|u(0)|^2/2 - cα ∫ (x/r^3)·V`, where `V = u div u - (u·∇)u`. Since `-x/r^3 = ∇(1/r)`, `V` is bounded with compact support, and `div V = (tr F)^2 - tr F^2 = 2 tr cof F`, it equals

`|u(0)|^2/2 - 2cα ∫ tr cof F dx/r`.    (1.4)

*Sorting.* So `r/c` times the integrand of the first integral, minus `2α tr cof F`, is `Q`. The parts are

- `(r/c) Φ_km F_kl F_ml = (α+2)|F|^2 + α|F^T θ|^2`, with `|F|^2 = a^2 + |p|^2 + |q|^2 + t^2/2 + |s|^2 + |w|^2` and `|F^T θ|^2 = a^2 + |p|^2`;
- `(r/c) α tr F Φ_im F_mi = α(a+t)( (α+2)(a+t) + αa ) = α( (2α+2)a^2 + (3α+4)at + (α+2)t^2 )`;
- `-2α tr cof F = -2α( det B + at - p·q ) = -α t^2/2 + α|s|^2 - α|w|^2 - 2α at + 2α p·q`, because `tr cof F` is the sum of the principal 2x2 minors, and `det B = t^2/4 - |s|^2/2 + |w|^2/2`.

The sum, term by term:

| term | first | second | third | sum |
|---|---|---|---|---|
| `a^2` | `(α+2) + α` | `α(2α+2)` | | `2(α+1)^2` |
| `t^2` | `(α+2)/2` | `α(α+2)` | `-α/2` | `(α+1)^2` |
| `at` | | `α(3α+4)` | `-2α` | `α(3α+2)` |
| `p·p` | `(α+2) + α` | | | `2(α+1)` |
| `q·q` | `α+2` | | | `α+2` |
| `p·q` | | | `2α` | `2α` |
| `s:s` | `α+2` | | `α` | `2(α+1)` |
| `w:w` | `α+2` | | `-α` | `2` |

This is (1.2). ∎

## 2. The exact range

**Theorem 2.** *Let `α > -1`. The inequality*

`∫ Lu · Φ_y u dx >= |u(y)|^2/2`  *for all `u` in `C_c^∞(R^3;R^3)`*    (2.1)

*holds if and only if `α^4 <= 24α^3 + 96α^2 + 120α + 48`. This is an interval `α_* <= α <= α^*`, with `α_* = -0.85899...` and `α^* = 27.63347...`. For `α_* < α < α^*` there is a `c_0 > 0` with*

`∫ Lu · Φ_y u dx >= |u(y)|^2/2 + c_0 ∫ |Du|^2/|x-y| dx`  *for all `u` in `C_c^∞(R^3;R^3)`.*    (2.1')

In terms of Poisson's ratio, `α = 1/(1-2ν)`, the interval contains every `ν` from -1 to 0.4819.

*Proof.* Let `y = 0`. *Fields that vanish near 0 suffice.* Multiply `u` by a function of `log r/log ε` that is 0 for `r < ε^2` and 1 for `r > ε`. This changes `∫ Q dx/r` by a quantity that tends to 0 with `ε`, since `∫ |Dη|^2 dx/r = O(1/|log ε|)`. The same holds for `Q - ε'|F|^2` with a constant `ε'`, which is used at the end.

*Separation.* For such a field, `∫ Q(θ,Du) dx/r = ∫∫ Q(θ, rDu) dθ d(log r)`, and `rDu` contains only `u`, its derivatives in `θ`, and `∂u/∂log r`. A Fourier transform in `log r` and an expansion in vector spherical harmonics reduce `Q` to the fields `r^{iτ} U(θ)`, `τ` real, where `U` is one of

`θ×∇Y`,  or  `fYθ + g∇Y` with `f, g` in `C`,

`Y` a spherical harmonic of degree `l`, `L = l(l+1)`, `∫Y^2 = 1`. Here `∇` is the gradient on the sphere, and `Q` is read as a Hermitian form. Different `τ` don't mix by Plancherel's theorem, and different `Y` and the two kinds don't mix by rotation and reflection symmetry.

For `θ×∇Y` we have `a = t = 0` and `q = -iτp`, so `Re p·q̄ = 0` and the form is not negative. For `l = 0` only `f` occurs, `p = q = 0`, `a = iτfY`, `t = 2fY`, `Re a t̄ = 0`, and it is not negative either. For the second kind with `l >= 1`, `r^{1-iτ}Du` has

`a = iτfY`,  `t = (2f-Lg)Y`,  `p = (f-g)∇Y`,  `q = iτg∇Y`,  `s = g·(trace-free Hessian of Y)`,  `w = 0`,

with `∫|∇Y|^2 = L` and `∫|trace-free Hessian|^2 = L(L-2)/2`. Put `T = τ^2`. The form in `(f,g)` has the matrix

`M_11 = 2(α+1)^2(T+2) + 2(α+1)L`,  `M_22 = L(α+2)( (α+1)L + T )`,  `M_12 = -2L(α+1)(α+2) - iτLα(3α+4)/2`,

and

`det M / L = 2(α+1)^2(α+2)T^2 + LT( 2(α+1)(α+2)( (α+1)^2 + 1 + 2(α+1)/L ) - α^2(3α+4)^2/4 ) + 2(α+1)^2(α+2)L(L-2)`.    (2.2)

*When is it positive?* `M_11 > 0`. A polynomial `AT^2 + BT + C` with `A > 0`, `C >= 0` is not negative on `T >= 0` if and only if `B >= -2√(AC)`. With `x = 1/L` this reads

`2(α+1)(α+2)( (α+1)^2 + 1 + 2(α+1)( x + √(1-2x) ) ) >= α^2(3α+4)^2/4`.    (2.3)

On `0 < x <= 1/2` the function `x + √(1-2x)` decreases, so the worst case is `x = 1/2`, that is `l = 1`:

`8(α+1)(α+2)(α^2+3α+3) >= α^2(3α+4)^2`,  or  `g(α) := -α^4 + 24α^3 + 96α^2 + 120α + 48 >= 0`.

If this holds, all forms are not negative, and (2.1) follows from (1.1). If it fails, the form for `l = 1` is negative for an open set of `τ`. A superposition of such fields with compact support in `log r` has `∫ Q dx/r < 0` and `u = 0` near 0, so (2.1) fails for its real or its imaginary part.

*The interval.* `g(-1) = -1`, `g(0) = 48`. On `(-1,0)`, `g'' = -12α^2+144α+192 > 0` and `g'(-1) = 4`, so `g` increases. For `α > 0` the coefficients of `g` change sign once, so there is one zero.

*The gradient term.* The form `Q - ε|F|^2` has the matrix with `M_11 - ε(T+L+2)`, `M_22 - εL(L+T)`, `M_12 + 2εL`. Its determinant divided by `L` is again `AT^2 + BT + C`, where now `C = L(L-2)( (α+1)(α+2) - ε )( 2(α+1) - ε )`, and `A` and `B/L` are polynomials in `ε` and `1/L`. So the condition that replaces (2.3) is continuous in `ε`, uniformly in `0 < x <= 1/2`. For `g(α) > 0` it holds strictly at `ε = 0`, hence for a small `ε > 0`, and `c_0 = cε`. The forms for `θ×∇Y` and `l = 0` bound `ε|F|^2` too, for small `ε`, as all terms on the diagonal of (1.2) are positive and the mixed ones vanish there. ∎

*Remark (a proof at every single point).* The rows of `cof Du` have divergence zero, and `D_b θ_m = (1-θθ^T)_mb/r`. So `∫ (1-θθ^T):cof Du dx/r = 0` for every `u`, and `(1-θθ^T):cof F = at - p·q`. One may therefore add `-2κ(at - p·q)` to `Q` for any real `κ`. For the right `κ` the form is then positive definite at every point, without harmonics, if and only if `|3α^2+2α-2κ| < 2√2(α+1)^2` and `(α+κ)^2 < 2(α+1)(α+2)`. Such a `κ` exists for `-0.8514 < α < 27.631`, which is almost the whole interval; `κ = 0` works for `-0.747 < α < 22.06`.

From now on `α_* < α < α^*`. The inequality (2.1') is (19) of Luo and Maz'ya, arXiv:0901.3186, in a wider range, and (f) below is their Theorem 1.5 in that range.

## 3. Every open set

`Ω` is any open set in `R^3`. `H(Ω)` is the closure of `C_c^∞(Ω; R^3)` for the norm `|Du|_2`; it lies in `L^6`, and its elements are extended by 0. The form `A(u,v) = ∫ Du:Dv + α div u div v` is symmetric, and `A(u,u) >= min(1,1+α)|Du|_2^2`, since `∫ (div u)^2 <= ∫ |Du|^2`. So for every `f` in `L^{6/5}(Ω)` there is exactly one `u` in `H(Ω)` with `Lu = f` in `Ω`, and `|Du|_2 + |u|_6 <= C|f|_{6/5}`.

**Theorem 3.** *Let `f` be in `L^{6/5}(Ω)`, `u` in `H(Ω)`, `Lu = f`. Then for almost every `y` in `R^3`*

`|u(y)|^2/2 + c_0 ∫ |Du|^2/|x-y| dx <= ∫ f·Φ_y u dx`.    (3.1)

*Proof.* *Step 1: `Ω` bounded and smooth, `f` in `C_c^∞(Ω)`.* Then `u` is smooth up to the boundary, and extended by 0 it is a Lipschitz field with compact support. Write the left side of (2.1') as `∫ Du:D(Φ_y u) + α div u div(Φ_y u)`. In this form (2.1') passes to `u` by mollifying, as the weights `|x-y|^{-1}` and `|x-y|^{-2}` are locally in `L^s` for `s < 3/2` and the derivatives are bounded and converge in every `L^{s'}`, `s' < ∞`. In `Ω` minus a small ball round `y` we integrate by parts again. `Φ_y u` vanishes on `∂Ω`, and the small sphere of radius `ε` contributes `O(ε)`; if `y` is on `∂Ω` it contributes `O(ε^2)`, as `|u| <= Cε` there, and if `y` is outside the closure of `Ω` there is no sphere. So this side is `∫ f·Φ_y u`.

*Step 2: any `Ω`, `f` in `C_c^∞(Ω)`.* Take bounded smooth open sets `Ω_1 ⊂ Ω_2 ⊂ ...` with union `Ω`, such that each compact subset of `Ω` lies in one of them, and `supp f ⊂ Ω_1`. The solution `u_n` in `H(Ω_n)` is the projection of `u` to `H(Ω_n)` for the inner product `A`, and the union of the `H(Ω_n)` is dense in `H(Ω)`. So `u_n -> u` in `H(Ω)`. `Φ_y f` is in `L^{6/5}` for every `y`, so the right sides converge. For a subsequence `u_n` and `Du_n` converge almost everywhere, and Fatou's lemma gives (3.1).

*Step 3: any `f` in `L^{6/5}(Ω)`.* Take `f_n` in `C_c^∞(Ω)`, `f_n -> f` in `L^{6/5}`. Then `u_n -> u` in `H(Ω)` and `|f_n||u_n - u| + |f_n - f||u| -> 0` in `L^1`. For `g` in `L^1(R^3)` the function `y -> ∫ |g(x)|/|x-y| dx` has over every ball an integral of at most `C(ball) |g|_1`. So the right sides of (3.1) converge in `L^1_loc` as functions of `y`, and for a subsequence almost everywhere. Fatou's lemma again. ∎

## 4. What follows

`Ω` is any open set, and `C` doesn't depend on it. `sup` means the essential supremum.

**(a) Bounded solutions.** *If `f` is in `L^{6/5}(Ω)`, `u` in `H(Ω)` and `Lu = f`, then* `sup|u| <= 2c_α sup_y ∫ |f(x)|/|x-y| dx`. *For `α >= 0` the constant is `1/(2π)`.*

*Proof.* First let `f` be bounded with bounded support. Then `f/|·-y|` is bounded in `L^{6/5}` uniformly in `y`, and `u` is in `L^6`, so by (3.1) `u` is bounded. Now (3.1) gives `(sup|u|)^2/2 <= c_α sup|u| sup_y ∫|f|/|x-y|`. In general cut `f` off where `|f| > k` or `|x| > k`. The right side doesn't increase, and the solutions converge to `u` in `L^6`. ∎

**(b) Maz'ya's inequality.** *Let `1 < q < 3`, `p = q/(q-1)`, `u` in `H(Ω)`, for example `u` in `W_0^{1,2}(Ω)`, with `Lu` in `L^p(Ω)` and `Du` in `L^q(Ω)`. Then* `sup|u|^2 <= 2c_α (q/(3-q)) |Lu|_p |Du|_q`. *For `α >= 0` this is the constant of Luo and Maz'ya (2015).*

*Proof.* Let `η = 1` on `B_R(0)`, `η = 0` outside `B_{2R}(0)`, `|D^jη| <= CR^{-j}`. Then `ηu` is in `H(Ω)`, and `L(ηu) = ηLu + f_R`, where `f_R` lives in the ring `R <= |x| <= 2R` and `|f_R| <= C(|Du|/R + |u|/R^2)`. Both parts are in `L^{6/5}`, since `p > 3/2 > 6/5`. For almost all `|y| < R/2`, (3.1) gives

`|u(y)|^2/2 <= c_α ∫ |Lu||u|/|x-y| dx + (C/R) ∫_ring ( |Du|^2 + |u|^2/R^2 ) dx`.

The last term is at most `(C/R)(|Du|_2^2 + |u|_6^2)` and tends to 0 as `R -> ∞`. The first is at most `c_α |Lu|_p | u/|x-y| |_q`, and Hardy's inequality says `| u/|x-y| |_q <= (q/(3-q)) |Du|_q`. It applies: `Du` is in `L^q(R^3)` and `u` in `L^6`, so `u` is in `L^{3q/(3-q)}`. ∎

For bounded `Ω` and `2 <= q < 3` the space `W_0^{1,q}(Ω)` lies in `W_0^{1,2}(Ω)`, so this covers all of it. For `q < 2` we assume that `u` is in `H(Ω)`, because for `u` that is only in `W_0^{1,q}(Ω)` the inequality fails even for the Laplacian. Let `Ω` be a ball without a closed segment in its interior, and `v` the potential of the segment minus the harmonic function in the ball with the same boundary values. Then `v` is harmonic in `Ω` and lies in `W_0^{1,q}(Ω)` for every `q < 2`, but it grows like the logarithm of the distance to the segment.

**(c) At the boundary.** *Let `B_2h` be a ball of radius `2h` with any centre, `u` in `W^{1,2}(B_2h)` with `ηu` in `H(Ω)` for all `η` in `C_c^∞(B_2h)`, and `Lu = 0` in `Ω ∩ B_2h`. Then for almost all `y` in the ball `B_h` with the same centre*

`|u(y)|^2 + ∫_{|x-y|<h/4} |Du|^2/|x-y| dx <= C h^{-3} ∫_{B_2h} |u|^2`,  *and* `sup_{B_h} |u| <= C h^{-3} ∫_{B_2h} |u|`.

*Proof.* Let `z` be in `B_h`, `η = 1` on `B_{h/2}(z)`, `η = 0` outside `B_{3h/4}(z)`, `|Dη| <= C/h`, `|D^2η| <= C/h^2`. `v = ηu` is in `H(Ω)`, and `Lv = f := -2(∇η·∇)u - uΔη - α∇η div u - α∇(u·∇η)`. `f` lives in the ring `h/2 <= |x-z| <= 3h/4`, is in `L^2`, and `|f| <= C(|Du|/h + |u|/h^2)`. Apply (3.1) to `v` with `y` in `B_{h/8}(z)`. In the ring `|x-y| >= 3h/8`, so

`|u(y)|^2/2 + c_0 ∫_{|x-y|<h/4} |Du|^2/|x-y| <= (C/h) ∫_ring |f||u| <= C ∫_ring ( |Du|^2/h + |u|^2/h^3 )`.

For a cut-off `ζ` that is 1 on `B_{3h/4}(z)` and 0 outside `B_h(z)`, testing `Lu = 0` with `ζ^2 u` gives exactly `A(ζu,ζu) = ∫ |u|^2|∇ζ|^2 + α (u·∇ζ)^2`, so `∫_ring |Du|^2 <= C h^{-2} ∫_{B_h(z)} |u|^2`. This is the first claim. The second follows from the first in the usual way: for `h <= s < t <= 3h/2` it gives `sup_{B_s}|u| <= C(t-s)^{-3/2} (sup_{B_t}|u| ∫_{B_2h}|u|)^{1/2} <= sup_{B_t}|u|/2 + C(t-s)^{-3} ∫_{B_2h}|u|`, and one iterates. ∎

**(d) Green's matrix.** *There is a matrix `G(x,y)`, `x != y` in `Ω`, with `u(x) = ∫ G(x,y) f(y) dy` for all bounded `f` with bounded support and the `u` in `H(Ω)` with `Lu = f`, and* `|G(x,y)| <= C/|x-y|`.

*Proof.* Inside `Ω` such a `u` is continuous. Fix `x` in `Ω`, a unit vector `e`, and smooth `φ_k >= 0` with integral 1 and support in `B_{1/k}(x)`. Let `g_k` in `H(Ω)` solve `Lg_k = φ_k e`. As `A` is symmetric, `∫ g_k·f = ∫ φ_k e·u -> e·u(x)`. By (a), `|∫ g_k·f| <= C sup_w ∫|f(z)|/|z-w| dz`, so the integral of `|g_k|` over any ball of radius `ρ` is at most `Cρ^2` (take `|f| <= 1` in the ball and 0 elsewhere). For `y != x`, `ρ = |x-y|/2` and `1/k < ρ` we have `Lg_k = 0` in `Ω ∩ B_ρ(y)`, so by (c) `|g_k| <= C/ρ` in `B_{ρ/2}(y)`. By interior estimates for `Lg = 0` a subsequence converges locally uniformly in `Ω` without `x`, to a field `g` with `|g(y)| <= C/|x-y|`. The bound for `g_k` holds up to `∂Ω`, and near `x` the integrals over `B_ρ(x)` are at most `Cρ^2` for all `k`; so `∫ g·f = lim ∫ g_k·f = e·u(x)` for every bounded `f` with bounded support. This determines `g`, so `g` depends linearly on `e` and not on the choices. It is `e^T G(x,·)`. ∎

**(e) A clamped body never amplifies.** *Let `S` in `R^3` be compact, `e` a vector, and `u` the elastic field outside `S` with `u = 0` on `S` and `u -> e` at infinity. That is, `u = e - w` with `Dw` in `L^2`, `w` in `L^6`, `ηu` in `H(R^3 \ S)` for all `η` in `C_c^∞(R^3)`, and `Lu = 0` outside `S`. Then for every `y` outside `S`*

`|u(y)|^2 + 2c_0 ∫ |Du|^2/|x-y| dx <= |e|^2`.

*Proof.* Far away `w = O(1/r)` and `Dw = O(1/r^2)`, because `w` times a function that is 0 near `S` and 1 far away is `Φ` convolved with a field of compact support. Let `η` be a smooth function of `log r/log R`, 1 for `r <= R` and 0 for `r >= R^2`. So `|Dη| <= C/(r log R)` and `|D^2η| <= C/(r^2 log R)`. Apply (3.1) to `ηu` in `R^3 \ S`. The right side is `∫ L(ηu)·Φ_y ηu`, over `R <= r <= R^2`. If we replace `u` by `e` in both places, it changes by at most `C ∫_R^∞ (r^{-4}/log R) r^2 dr -> 0`. And by Theorem 1, `∫ L(ηe)·Φ_y ηe = |e|^2/2 + O( ∫ |Dη|^2 dx/r ) = |e|^2/2 + O(1/log R)`. This gives the claim for almost every `y`. Outside `S` the field `u` is smooth, and by Fatou's lemma the integral is lower semicontinuous in `y`, so it holds for every `y`. ∎

**(f) Wiener's test.** *Let `0` be a boundary point of `Ω` with `∫_0^1 cap(B̄_ρ \ Ω) ρ^{-2} dρ = ∞`, `cap` the usual electrostatic capacity. Then for every `f` in `C_c^∞(Ω)` the solution `u` in `H(Ω)` of `Lu = f` tends to 0 at 0.*

*Proof.* Let `A_j` be the ring `2^{-j} <= |x| <= 2^{1-j}`, `A_j'` the ring `2^{-j-1} < |x| < 2^{2-j}`, and `γ_j = 2^j cap(A_j \ Ω) <= C`. Capacity is subadditive and a point has capacity 0, so the divergence of the integral implies `Σ γ_j = ∞`. Two facts are needed.

- *Poincaré's inequality with capacity:* `4^j ∫_{A_j'} |u|^2 <= (C/γ_j) ∫_{A_j'} |Du|^2`. By density let `u` be in `C_c^∞(Ω)`, by scaling let `j = 0`, and let `v` be a component of `u` and `m` its mean over `A_0'`. Then `∫|v-m|^2 <= C∫|Dv|^2`. If `m != 0`, then `(m-v)/m`, times a cut-off that is 1 on `A_0`, is 1 on `A_0 \ Ω` and has energy at most `C∫|Dv|^2/m^2`. So `m^2 cap(A_0 \ Ω) <= C∫|Dv|^2`.
- `∫ |Du|^2/|x| dx < ∞`: the right side of (3.1) is bounded in `y`, as `u` is bounded by (a). Let `y -> 0` and use Fatou's lemma.

Let `η_j = 1` for `|x| <= 2^{-j}` and `η_j = 0` for `|x| >= 2^{1-j}`, with the usual bounds. For large `j` we have `Lu = 0` where `η_j != 0`. Apply (3.1) to `η_j u`, with `|y| < 2^{-j-1}`. As in (c),

`|u(y)|^2 <= C 2^j ∫_{A_j} ( |Du|^2 + 4^j|u|^2 ) dx <= (C/γ_j) d_j`,  `d_j = ∫_{A_j'} |Du|^2/|x| dx`.

Now `Σ d_j < ∞` and `Σ γ_j = ∞`, so `d_j/γ_j` is as small as we like for some large `j`. For this `j` the bound holds in the whole ball `|y| < 2^{-j-1}`. ∎

(a), (b) and the inequality `|u| <= |e|` in (e) don't use the gradient term, so they also hold for `α = α_*` and `α = α^*`.

## 5. What the weight cannot do

By Theorem 2 the weight `Φ` fails for `α > α^*`, that is for nearly incompressible materials, and for `-1 < α < α_*`. Luo and Maz'ya had shown that it fails for `α < -0.902` and for `α > 39.450`. All this says nothing against bounded solutions for these `α`. It says that this test field alone is not enough there.
