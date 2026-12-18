---
rg: 2
id: elastic-fields-stay-bounded-near-held-sets-in-surfaces-pf
kind: route
title: "From the plane to surfaces: the weighted form is half the square at the pole plus a form without constants, and that changes little with the slope"
target: elastic-fields-stay-bounded-near-held-sets-in-surfaces
requires: [flat-held-sets-never-lengthen-displacements]
---

`Lu = -Δu - α∇div u` in `R^3`, `κ = α/(α+2)`, `Φ` the fundamental matrix, `P` the plane `x_1 = 0`, as on the page `flat-held-sets-never-lengthen-displacements-proof`, called "the flat page" here. `α >= -0.86` is fixed. Constants `C`, `c > 0` may depend on `α`, on nothing else unless said. Further `σ_ij(V) = ∂_iV_j + αδ_ij div V`, so `LV = -∂_iσ_ij(V)`, and `∇V:σ(W) = ∇W:σ(V)`. The norm that counts is

`N(V) = ∫ |∇V|^2 |x|^{-1} dx`.

It doesn't change under dilations, and it is 0 for constants.

`Γ` is the graph `x_1 = ψ(x')` of a Lipschitz function on `R^2` with `ψ(0) = 0` and `|∇ψ| <= ε`. Let `θ(y) = (y_1+ψ(y'), y')`. It maps `P` to `Γ`, 0 to 0, and has determinant 1.

## 1. The form without constants

Let `V` be a field in `R^3` that is smooth near 0, is `O(1/|x|)` at infinity, has `N(V) < ∞`, and for which `LV = F` is in `H^{-1}` with compact support not containing 0. Put `S_t = θ({|y| = e^t})`, a closed surface round 0, and let `b(t)` be the mean of `V(θ(y))` over `|y| = e^t`. On `S_t` we write `b` for `b(t)`; `t` is a function of `x`.

**Lemma 1.** `<F, ΦV> = |V(0)|^2/2 + R(V)`, *with*

`R(V) = ∫ [ σ(V):Φ∇V + σ_ij(V)∂_iΦ_jk (V-b)_k - (V-b)_jσ_ij(Φe_k) b_k'(t)∂_it ] dx`, *and* `|R(V)| <= C N(V)`.

Here `(Φ∇V)_ij = Φ_jk∂_iV_k`.

*Proof.* `<F,ΦV> = ∫σ_ij(V)∂_i(Φ_jkV_k)dx`; near 0 there is no contribution, because `∇V` is bounded there and `Φ = O(1/|x|)`. The product rule gives the first two terms of `R` and

`∫ σ_ij(V)∂_iΦ_jk b_k dx = ∫ ∂_iV_j T_ij dx`, `T_ij = σ_ij(Φe_k)b_k(t)`.

Outside 0 one has `∂_iσ_ij(Φe_k) = 0`, so `∂_iT_ij = σ_ij(Φe_k)b_k'∂_it`. The flux of `σ(Φe_k)` through any closed surface round 0 is `-e_k`. Integration by parts outside a small `S_t` gives

`|V(0)|^2 - ∫V_jσ_ij(Φe_k)b_k'∂_it dx`.

In the last integral split `V = b + (V-b)`. As `∂_it dx = n_i dS dt`, the part with `b` is `-∫ b_j(t)(-δ_jk)b_k'(t)dt = ∫ b·b'dt = -|V(0)|^2/2`, since `b -> V(0)` for `t -> -∞` and `b -> 0` for `t -> ∞`. This is the formula.

The bound: `|Φ| <= C/|x|`, `|∇Φ| <= C/|x|^2`, `|∇t| <= C/|x|`. By Poincaré's inequality on spheres the integral of `|V-b|^2|x|^{-3}` is at most `CN(V)`, and `|b'(t)|^2 <= Ce^{2t}` times the mean of `|∇V|^2` over `S_t`, so `∫|b'|^2dt <= CN(V)`. ∎

`R` contains only `∇V`, `V-b` and `b'`. So constants drop out, and this is what makes the step to `Γ` possible.

*Credit.* For smooth `V` and round spheres this is due to G. Luo and V. Maz'ya, *Wiener type regularity of a boundary point for the 3D Lamé system* ([arXiv:0901.3186](https://arxiv.org/abs/0901.3186)), Lemmas 2.1 and 2.2, who also say that the constants cancel and what it is good for. Added here are the sheared spheres and a force that is only in `H^{-1}`.

## 2. In the plane the form is strictly positive

**Lemma 2.** *There is `c_0 > 0` such that `R(V) >= c_0N(V)` for `ε = 0` and every `V` with `N(V) < ∞` and `LV = 0` outside `P`.*

*Proof.* Such a `V` is given by its values `v` on `P`, up to constants. Let `[v]` be the norm defined below. By the trace theorem, ring by ring, and `∫|b'|^2dt <= CN(V)` one has `[v]^2 <= CN(V)`, and the second half of this proof gives `N(V) <= C[v]^2`. So by density let `v` be smooth with compact support in `P∖{0}`. (Constants matter only for the mode `b(t)`, and there functions with compact support in `t` are dense for the norm `∫|b'|^2dt` near frequency 0.) Then `V(0) = 0`, `ΦV` is bounded near 0, and Lemma 1 holds with `R(V) = <LV,ΦV>`. The jump of the traction on `P` is a multiple of `Av` for the parallel part and of `|D|v_1` for the normal one. So by Step 2 of the flat page `R(V)` is a positive multiple of

`Σ_m ∫ v̂_m(s)^*H_m(s)v̂_m(s)ds`

for the parallel part, and for the normal part the same with the scalars `ReT_1` of index `m`, that is (4) there with `n = |m|`.

*Lower bounds.* Let `N = m^2+s^2`. By (2) and Step 5 of the flat page, for `κ` in `[-0.7544, 1]`

`det H_m(s) >= c(N^2-m^2+s^2)/N`,

because `κ^4 <= 0.33 < 0.36 <= 6(1+κ)^2` at the lower end, and the quotient is smaller elsewhere. For `|m| >= 2` this is `>= cN`, while the trace is at most `CN^{1/2}`. So `H_m(s) >= c(1+|m|+|s|)`. For `m = 0` the same holds by (4), with the remark below. For `m = 1` the determinant is at least `cs^2` and the trace at most `C(1+|s|)`, so for `|s| >= 1` again `H_1(s) >= c(1+|s|)`. The constant fields are the component with `q = 0`. Its diagonal entry in `H_1(s)` is `O(s^2)` for `|s| <= 1`: it is even in `s`, analytic, and 0 for `s = 0`, because `A` annihilates constants. So `H_1(s) - δ diag(1, s^2)` has for small `δ` and `|s| <= 1` a positive determinant and a positive trace. Together: `R(V) >= c[v]^2`, where `[v]^2` is the sum of `(1+|m|+|s|)|v̂|^2` over all components except the constant direction, and of `s^2(1+|s|)^{-1}|v̂|^2` over that one. For `n >= 0` the number `Re[(n+z)ε_n/ε_{n+1}]` is `>= c(n+|s|)` for large `n+|s|`, because its argument tends to 0 or stays between `-(a_n-a_{n+1})` and 0, and for `n = 0` it is `~ s^2` near `s = 0`.

*And `N(V) <= C[v]^2`.* There is an extension of `v` with this bound: for frequencies `|s| <= 1` of the constant direction the field `b(log|x|)`, with `N = 4π∫|b'|^2dt`, and for all others the usual extension from `H^{1/2}` to `H^1`, ring by ring. `V` differs from it by the solution of a problem in the two half-spaces with values 0 on `P` and a right side in divergence form. By Lemma 3 this solution is bounded in the norm `N`, too. ∎

**Lemma 3** (a case of a theorem that goes back to V. Kondratiev). *Let `G_i` be fields in a half-space with boundary `P` and `∫|G|^2|x|^{-1}dx < ∞`. Then there is exactly one `D` with `D = 0` on `P`, `LD = -∂_iG_i` and `N(D) < ∞`, and `N(D) <= C∫|G|^2|x|^{-1}dx`.*

*Proof.* As `D = 0` on `P`, `∫|D|^2|x|^{-3}dx <= CN(D)`. Test with `|x|^{-1}w`. In the variables `t = log|x|` and `ω = x/|x|` this gives a bounded form whose coefficients don't depend on `t`. For the frequency `s` it is a form on `H^1_0` of the half sphere. By Gårding's inequality its real part is at least `c(|∇_ωu|^2 + s^2|u|^2) - C|u|^2`, integrated. So it can be inverted for large `|s|`, and for the other `s` if its kernel is 0. A `u(ω)` in the kernel gives a solution `r^{is}u(ω)` in the half-space that is 0 on `P`. It has finite energy near 0, and a point has capacity zero. So the equation holds across 0, and the field is smooth up to `P` there, with the value 0 at 0. But `|r^{is}u(ω)|` doesn't depend on `r`. So `u = 0`. The inverse is continuous in `s`, so it is bounded. ∎

## 3. For small slope it stays positive

**Proposition 2.** *There are `ε_0 > 0` and `c > 0` such that for `ε <= ε_0` and every `V` as in Section 1 with `LV = 0` outside `Γ`*

`<F, ΦV> >= |V(0)|^2/2 + cN(V)`.

*Proof.* Let `W = V∘θ`, a function of `y`. We write `R(V)` in the coordinates `y`. The mean `b(t)` is that of `W` over a round sphere. Everything else changes by small factors: `∇θ = I + O(ε)`, `Φ(θ(y)) = Φ(y) + O(ε/|y|)`, `∇Φ(θ(y)) = ∇Φ(y) + O(ε/|y|^2)`, because `|θ(y)-y| <= ε|y|`. So `|R(V) - R_0(W)| <= CεN(W)`, where `R_0` is the form of the case `ε = 0`.

In both half-spaces `W` solves a system in divergence form whose coefficients differ from those of `L` by `O(ε)`. Let `D` be the field with `D = 0` on `P` and `LD = LW` in both half-spaces. By Lemma 3 `N(D) <= Cε^2N(W)`. `V_0 = W - D` satisfies `LV_0 = 0` outside `P`. By Lemma 2 `R_0(V_0) >= c_0N(V_0)`. `R_0` is a bounded quadratic form for `N`, so

`R(V) >= c_0N(V_0) - CεN(W) >= (c_0 - C'ε)N(W)`,

and `N(W) >= cN(V)`. ∎

## 4. Bounds near a surface

`ε_0` is from now on the smaller one of the number in Proposition 2 and the one needed in part (b) below.

**Theorem 3.** *Let `ε <= ε_0`, `B` the ball of radius `R` round a point `z` of `Γ`, `S` a closed set with `S ∩ B` contained in `Γ`, `u` in `H^1(B)`, `u = 0` on `S ∩ B` and `Lu = 0` in `B` outside `S`. Then `|u(y)|^2 <= C` times the mean of `|u|^2` over `B`, for all `y` outside `S` with `|y-z| < cR`.*

*Proof.* Let `R = 1` and `M` the norm of `u` in `L^2(B)`.

*(a) Points of `Γ` outside `S`.* Let `y` be such a point with `|y-z| < 1/4`, taken as the new 0. Define `χ`, `v = χu`, `f`, `F`, `g = Φ*f` and `w = g-v = Φ*F` as in the proof of Theorem 2 on the flat page. `F` lives on `S`, and `w = g` there. By Proposition 2 and the calculation on the flat page

`|w(0)|^2/2 + cN(w) <= <F,Φw> = g(0)·w(0) + <F, χ_1Φ(g-g(0))> <= CM|w(0)| + CM^2`.

So `|u(y)| <= CM`, and as `∇g` is bounded by `CM` near 0, `∫_{|x-y|<ρ}|∇u|^2dx <= CρM^2` for `ρ < 1/8`.

*(b) Means round a point `z_0` of `Γ`, near `z`: the mean of `|u|^2` over the ball `B(z_0,d)` is at most `CM^2` for `d < c`.* Let `d'` be the distance of `z_0` from `Γ∖S`. If `d' <= 4d`, there is a point `y` of `Γ∖S` with `|y-z_0| <= 5d`, and (a) bounds the energy in `B(z_0,d)` by `CdM^2`. On `Γ` one has `|u| <= CM` by (a), or `u = 0`. The mean of `|u|^2` over `B(z_0,d)` is at most `C(sup|u|^2 + d^{-1}∫|∇u|^2dx)`, the supremum over `Γ ∩ B(z_0,d)` and the integral over `B(z_0,d)`. This gives the claim. If `d' > 4d`, then `u = 0` on `Γ ∩ B(z_0,d')`. For radius `d'/4`, or for a fixed radius if `d'` is large, the claim is known by the first case or from `M`. From there to `d` one uses that `u = 0` on `Γ`. Let `E(ρ)` be the energy of `W = u∘θ` in the half ball of radius `ρ` on one side, and `H` the solution of `LH = 0` there with the values of `W` on the boundary. Then `∫|∇(W-H)|^2 <= Cε^2E(ρ)`, and `∫|∇H|^2 <= Cτ^3E(ρ)` over the half ball of radius `τρ`, for `τ <= 1/2`. So `E(τρ) <= C(τ^3+ε^2)E(ρ)`. Choose `τ` small, then `ε` small: `E(ρ) <= C(ρ/ρ_0)^2E(ρ_0)` for `ρ < ρ_0 = d'/16`, or a fixed `ρ_0` if `d'` is large; then the ball of radius `2ρ_0` lies where the claim is known. As `u = 0` on `Γ`, the mean of `|u|^2` over the ball of radius `ρ` is at most `CE(ρ)/ρ`, so at most `CE(ρ_0)/ρ_0`, and by Caccioppoli's inequality at most `C` times the mean over the ball of radius `2ρ_0`.

*(c) Points `y` outside `Γ`.* Let `d` be the distance of `y` from `Γ`, `z_0` a nearest point. In the ball `B(y,d)` `u` is a solution, so `|u(y)|^2` is at most `C` times the mean over `B(y,d/2)`, so at most `C` times that over `B(z_0,2d)`. Use (b). ∎

**Corollary.** *Let `D` be a bounded domain with smooth boundary and `S` a compact set in `D` that lies in an embedded surface of class `C^1`. Let `u` in `H^1_0(D∖S)` solve `Lu = f` with `f` smooth and 0 near the boundary of `D∖S`. Then `u` is bounded.*

*Proof.* Near each point the surface is, after a rotation, the graph of a function with slope below `ε_0`, and `L` doesn't change under rotations. A cut-off outside a small ball extends the function to `R^2`, with a slope that is still below `ε_0` if the slope in the ball is small enough. Theorem 3 gives a bound near each point of `S`, and `S` is compact. ∎

## 5. Checks by calculation

- Lemma 1 for sums of three Gaussian fields, `α = -0.8, 0, 2, 30`, with round spheres and with the spheres sheared by a map `θ` of slope up to 0.6: both sides agree in 6 to 7 digits in all 16 cases.
- The lower bound in Lemma 2 for `m = 0..24` and `|s| <= 60`: the smallest eigenvalue of `H_m(s)` relative to the weights `(1+m^2+s^2)^{1/2}`, and `s^2(1+s^2)^{-1/2}` for the constant direction, is 0.0487 for `κ = -0.7544`, 0.22 for `κ = -0.5` and at least 0.44 for `κ = 0, 0.5, 1`. For the normal part it is 0.70.
- The reader's own program: the largest value of `(1/2)|V(0)|^2/<F,ΦV>` over all forces on a surface, for a cone, a roof with an edge through 0, waves in `log r` and three-fold waves, slopes 0, 0.1, 0.3 and 1, and `κ = 0.3, 0.9, 1, -0.7544`. The form was positive in all 64 cases and the value at most 0.80. The grid is coarse.

None of this is part of the proof.
