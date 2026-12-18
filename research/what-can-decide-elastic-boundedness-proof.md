---
rg: 2
id: what-can-decide-elastic-boundedness-proof
kind: route
title: "A second test field would have to be the fundamental matrix again, by scaling and averaging; and no held body turns the force more than a needle does, because the fundamental matrix is at most its largest eigenvalue"
target: what-can-decide-elastic-boundedness
requires: [unbounded-elastic-fields-for-alpha-near-minus-one, elastic-fields-are-bounded-in-arbitrary-domains]
artifacts: []
---

## Notation

`Lu = -Δu - α∇div u` in `R^3`, `α > -1`; `Φ(x) = (c/r)((α+2)1 + αθθ^T)`, `c = 1/(8π(α+1))`, `r = |x|`, `θ = x/r`, is the fundamental matrix. `U_S e` and `C_S` are as on the page `unbounded-elastic-fields-for-alpha-near-minus-one-proof`: `U_S e` is the field that is 0 on the compact set `S`, solves `Lu = 0` outside and tends to `e`, and `U_S(x)e = e - Φ(x)C_S e + O(|x|^{-2})`. `[α_*, α^*]`, about `[-0.859, 27.633]`, is the interval in which `∫ Lw·Φw dx >= 0` for all `w` in `C_c^∞(R^3\{0})`; see `elastic-fields-are-bounded-in-arbitrary-domains-proof`.

## 1. No other scale-invariant local test field

**Theorem 1.** *Let `α` be outside `[α_*, α^*]`. There are no field `V(x,v)`, defined for `x != 0` and `v` in `R^3`, smooth in `x`, with a derivative `D_vV` that is continuous in `(x,v)`, with `V(x,0) = 0` and `V(λx,v) = λ^{-1}V(x,v)`, and no `m, C > 0` with*

`∫ Lu·V(x,u) dx >= C|u(0)|^m`  *for all `u` in `C_c^∞(R^3;R^3)`.*

`V(x,0) = 0` is what makes `V(x,u)` a test field in every domain. `V = Φ(x)v` is the weight of Luo and Maz'ya. They showed in 2007, for elliptic systems of second order in general, that among the weights `Ψ(x)u` with `Ψ` smooth and homogeneous only `Φ` times a constant matrix can work; the first step below is the same statement for `V` that need not be linear. `V` may depend on `u` in any such way, for example `Φ(x)|v|^s v`, but not on `Du`.

*Proof.* Suppose there is one, and let `J(u)` be the left side. The mean of `R^{-1}V(Rx,Rv)` over all rotations `R` has the same properties, so we may assume `V(Rx,Rv) = RV(x,v)`. For `e != 0` let `u_e` be a field in `C_c^∞` that is `e` on a large ball. By scaling, `J(u_e)` doesn't depend on the size of this ball. Let `w` be in `C_c^∞(R^3\{0})`, and add to `u_e` the sum of `n` copies `tw(x/λ_i)` with disjoint supports in this ball. As `J` is invariant under scaling and `Lu_e = 0` there,

`J = J(u_e) + n( t∫Lw·V(x,e) + t^2∫Lw·D_vV(x,e)w + o(t^2) )`.    (1)

*First order.* If `∫Lw·V(x,e) != 0` for one `w`, then for a small `t` of the right sign (1) tends to `-∞` with `n`, but `J >= 0`. So `L_xV(·,e) = 0` for `x != 0`, and since `V(·,e)` is homogeneous of degree -1, `V(x,e) = Φ(x)k(e)`. By symmetry `k(e) = g(|e|)e`.

*Second order.* So by (1) `∫Lw·ΦKw >= 0` for every `w`, with `K = Dk(e) = g(τ)1 + τg'(τ) êê^T`, `τ = |e|`, `ê = e/τ`. Take the mean over all directions `ê`:

`(g + τg'/3) ∫Lw·Φw >= 0`.

Outside `[α_*, α^*]` there is a `w` for which the integral is negative. So `(τ^3 g)' = 3τ^2(g + τg'/3) <= 0`. `g` is bounded near 0, as `V` is differentiable in `v` at 0. So `τ^3 g -> 0` for `τ -> 0`, and `g <= 0`.

*The value at the pole.* Let `u = φ(x)e`, where `φ` goes slowly in `log r` from 1 to 0. Then `J(u) -> ∫_0^{|e|} g(τ)τ dτ <= 0`: with `T_{klm} = D_lΦ_{km} + αδ_{kl}D_iΦ_{im}` and `P'(φ) = g(φ|e|)φ` the terms with one derivative of `φ` are `T_{klm}e_ke_m D_lP(φ)`, and `D_lT_{klm} = -δ_{km}δ_0`; those with two are at most `C∫|∇φ|^2 dx/r -> 0`. This contradicts `C|e|^m > 0`. ∎

**A weight made for one domain.** *Let `α` be outside `[α_*, α^*]`, `Ω` open, `p` in `Ω`, and let `P(x)` be a matrix with `LP = δ_p 1` in `Ω`. Then `∫ Lu·Pu dx`, for `u` in `C_c^∞(Ω)` with `u(p) = e`, has no lower bound.*

*Proof.* Let `p = 0`. Near 0 we have `P = Φ + Q` with `LQ = 0`, so `Q` is smooth there. Take `w` in `C_c^∞(R^3\{0})` with `∫Lw·Φw = -c < 0`, and `u_e` in `C_c^∞(Ω)` with `u_e = e` in a ball round 0. Add `n` copies `w(x/λ_i)` with disjoint supports in this ball, away from 0. The terms of first order in `w` are `∫w(x/λ_i)·LPe = 0`. Those of second order are `-c + λ_i∫Lw(y)·Q(λ_i y)w(y)dy = -c + O(λ_i)`. With `λ_i -> 0` the sum tends to `-∞` with `n`. ∎

**A weight with a pole that is spread out.** *Let `α` be outside `[α_*, α^*]`. Let the compact set `S` lie in a closed ball `B` with centre `q` and radius `b`, let `ρ >= 0` be smooth with integral 1 and compact support outside `B`, and let `P(x)` be a matrix with `LP = ρ1` in `R^3\S` and `P -> 0` at infinity. Then `∫ Lu·Pu dx < 0` for some `u` in `C_c^∞(R^3\S)`.*

*Proof.* Suppose the integral is never negative.

1. Take `u = φ(x) cos(k·x) e` with `k ⊥ e` and `|k| -> ∞`. The leading term is `(|k|^2/2) ∫ φ^2 e·Pe`. So `e·P(x)e >= 0` for all `x` outside `S` and all `e`, and `tr P >= 0`.
2. Let `P̄` be the mean of `R^{-1}P(q+Ry)R` over all rotations and reflections `R`, for `|y| > b`. The integral with `P̄` is not negative either, for `u` with support in `|y| > b`. `Φ*ρ - P` solves `LV = 0` outside `S` and tends to 0, so its mean is `fΦ(y) + gD^2(1/|y|)` with numbers `f`, `g`.
3. `tr D^2(1/|y|) = 0`, and `tr Φ` is a constant times `1/|y|`. So for `|y| = s`, `s` slightly larger than `b`, `tr P̄` is this constant times `∫ρ(x)/|x-q| dx - f/s`. By 1 it is not negative. For `s -> b` this gives `f <= b∫ρ(x)/|x-q| dx < 1`.
4. Outside a ball that contains the support of `ρ` we have `P̄ = (1-f)Φ + g'D^2(1/|y|)`. Take `w` in `C_c^∞(R^3\{0})` with `∫Lw·Φw < 0` and `u(y) = w(y/λ)`. The integral is `(1-f)∫Lw·Φw + O(λ^{-2})`, so it is negative for large `λ`. ∎

## 2. No held body turns the force more than a needle

`cap S = min ∫|Dh|^2` over `h` with `h = 1` on `S` is the harmonic capacity (`4π` for the unit ball).

**Lemma.** *Let `cap S > 0`, `κ = (α+2)/(2α+2)`. Then*

- *for `-1 < α <= 0`:  `1/cap S <= C_S^{-1} <= κ/cap S`;*
- *for `α >= 0`:  `1/((1+α)cap S) <= C_S^{-1} <= 1/cap S`.*

*For `α != 0` the quotient of two eigenvalues of `C_S` is strictly less than `κ`, or than `1+α`.*

*Proof.* By duality `f·C_S^{-1}f` is the least energy `E(F) = ∫∫F·ΦF` of a force `F` on `S` with total `f`. In the same way `|f|^2/cap S` is the least value of `E_0(F) = ∫∫F·F/(4πr)`, reached by `F = fμ`, where `μ >= 0` is a measure on `S` of total mass 1. In Fourier variables

`E(F) = (2π)^{-3} ∫ ( |F̂|^2 - (α/(1+α)) |ξ·F̂|^2/|ξ|^2 ) dξ/|ξ|^2`.

For `α <= 0` this is at least `E_0(F)`, for `α >= 0` it is between `E_0(F)/(1+α)` and `E_0(F)`. This gives all bounds but one. For the upper one with `α <= 0` take `F = fμ`. Since `f·Φ(x)f <= c(α+2)|f|^2/r` and `μ >= 0`, `E(F) <= 4πc(α+2)|f|^2/cap S = κ|f|^2/cap S`.

The comparisons of `E` with `E_0(F)` are strict for `f != 0`, `α != 0`: otherwise `ξ·F̂(ξ) = 0` for all `ξ`, so `ω·F̂(tω) = 0` for every unit vector `ω` and `t > 0`, and `t -> 0` gives `f = F̂(0) = 0`. So for `α < 0` the lower bound is never reached, for `α > 0` the upper one, and the quotients are strictly smaller than those of the bounds. ∎

For `α < 0` the quotient of the eigenvalues of `C_S` tends to `κ` for a thin needle, so the bound `κ` is sharp. (For `α > 0` a thin needle has `(2α+2)/(α+2)`, which is less than `1+α`.)

**Theorem 2.** *Let `α_0 = -(12-4√2)/7 = -0.90616...`, and let `α_1 = 35.7...` be the positive root of `8(α+1)(α+2)^3 = α^2(3α+4)^2`. For `α_0 <= α <= α_1` every held body shortens the displacement far away: for every compact `S` with `cap S > 0` there is an `r_S` with `|U_S(x)e| < |e|` for all `|x| > r_S` and all `e != 0`. For `-1 < α < α_0` this is false for every needle that is thin enough.*

*Proof.* `|U_S(x)e|^2 = |e|^2 - 2e·Φ(x)C_Se + O(|x|^{-2})`. We need `Φ̂e·C_Se > 0` for all `e != 0`, `Φ̂ = (α+2)1 + αθθ^T`. If the eigenvalues of a positive symmetric matrix `A` have the quotient `k` at most, the angle between `e` and `Ae` is at most `arcsin((k-1)/(k+1))`. So it is enough that these two angles for `Φ̂` and `C_S` add up to less than 90°. The unit vectors `θ`, `e` run through a compact set, so then `Φ̂e·C_Se` has a positive lower bound.

*`α < 0`.* The quotient is `κ` for `Φ̂` and less than `κ` for `C_S`. So `(κ-1)/(κ+1) <= sin 45°` is enough. This is `κ <= 3+2√2`, or `α >= α_0`.

*`α > 0`.* The quotients are `(2α+2)/(α+2)` and less than `1+α`, the sines `α/(3α+4)` and less than `α/(α+2)`. So `α^2/(3α+4)^2 + α^2/(α+2)^2 <= 1` is enough, which is `α^2(3α+4)^2 <= 8(α+1)(α+2)^3`. For `α = 0` both matrices are multiples of 1.

The last statement is Theorem 2 on `unbounded-elastic-fields-for-alpha-near-minus-one-proof`. ∎
