---
rg: 2
id: held-bodies-shorten-far-displacements-proof
kind: route
title: "Two harmonic functions that vanish on the held set give the field eta grad v - v grad eta: it vanishes there too and has divergence 0; the monotonicity formula of Alt, Caffarelli and Friedman bounds its slope by the slope at infinity"
target: held-bodies-shorten-far-displacements
requires: [unbounded-elastic-fields-for-alpha-near-minus-one, what-can-decide-elastic-boundedness]
artifacts: []
---

## Notation

`Lu = -Δu - α∇div u` in `R^3`. For a compact set `S` of positive capacity, `h` is its harmonic potential (`h = 1` on `S`, `h -> 0` at infinity), `cap S = ∫|∇h|^2 dx`, so `4π` for the unit ball, and `μ` is the equilibrium charge, of total mass `cap S`. The force matrix is given by

`e·C_S(α)e = min ∫ |∇w|^2 + α(div w)^2 dx` over fields `w` with `w = e` on `S` and `w -> 0` at infinity.    (1)

Here "`w = e` on `S`" is meant up to a set of capacity zero. `e` is a unit vector, `∂_e` the derivative along it. From (1), `C_S` grows with `α >= 0` and with `S`, and `C_S(α) >= cap S` for `α >= 0`. A field with `div w = 0` gives an upper bound that is good for all `α` at once.

## 1. The force on any held set is at most four times its capacity

**Theorem 1.** *For every compact set `S` of positive capacity, every `α >= 0` and every unit vector `e`*

`cap S <= e·C_S(α)e <= 4 cap S`,

*and the mean of `e·C_S(α)e` over all directions is at most `(8/3) cap S`.*

For each single `α` Theorem 5 in Section 6 gives a better constant, `(4α+6)/(α+6)`. It is built on the field of this section.

*Proof.* The lower bound is clear from (1), component by component. For the upper bound let `S` first have a smooth boundary. (In general `S` is the intersection of a falling sequence of such sets `S_j`, `cap S_j -> cap S`, and `C_S <= C_{S_j}`.)

*Two functions that vanish on `S`.* Let `η = 1 - h`, and let `v` be the harmonic function outside `S` with `v = 0` on `S` and `v = e·x + O(1/r)` at infinity. Both are set to 0 on `S`, and they are 0 in the closed rooms of `S`, if there are any. Elsewhere `η > 0`. Let

`u = η∇v - v∇η`,  `w = e - u`.

*This is an admissible field.* `div u = ηΔv - vΔη = 0`. On `S` both `η` and `v` are 0, so `u = 0` and `w = e`. At infinity `w = O(1/r)` and `∇w = O(1/r^2)`, since `∇η = O(1/r^2)` and `v = O(r)`.

*Its energy.* As `div w = 0`, `∫|∇w|^2 = ∫|curl w|^2 + ∫∂_i(w_j∂_jw_i)`. The last integral is a boundary term. On `S` the derivatives of `w` along the surface are 0, so `∂_jw_i = n_ja_i` with `a·n = div w = 0`, and `w_j∂_jw_in_i = (e·n)(a·n) = 0`; so it is 0. With `curl u = 2∇η×∇v` we get

`e·C_S(α)e <= 4∫|∇h×∇v|^2 dx`.    (2)

*The slope of `v`, up to multiples of `η`.* At a point `z` outside `S` with `η(z) > 0` let `b(z) = ∇v(z) - (v(z)/η(z))∇η(z)`. Then `∇h×∇v = ∇h×b`. We claim

`|b(z)| <= 1`.    (3)

This is the slope of `v` at infinity. Let `V = v - aη` with the number `a = v(z)/η(z)`. Then `V(z) = 0` and `∇V(z) = b(z)`. The functions `V^+` and `V^-` are continuous on `R^3`, not negative, 0 on `S`, subharmonic, and at each point one of them is 0. By the monotonicity formula of Alt, Caffarelli and Friedman

`J(r) = r^{-4} ∫_{B_r(z)} |∇V^+|^2/|x-z| dx · ∫_{B_r(z)} |∇V^-|^2/|x-z| dx`

does not fall when `r` grows. Near `z` the function `V` is linear up to second order, so `J(r) -> π^2|b(z)|^4` for `r -> 0`: over a half ball `∫dx/|x-z| = πr^2`. At infinity `∇V = e + O(1/r^2)` and `V = e·x - a + O(1/r)`, so `J(r) -> π^2` for `r -> ∞`; near `S` the slope of `V` is bounded, and this part disappears when it is divided by `r^2`. This gives (3).

*End.* In closed rooms `∇h = 0`, so they add nothing to (2). By (2) and (3) `e·C_Se <= 4∫|∇h|^2|b|^2 dx <= 4 cap S`. For the mean let `Be` be the vector `b` that belongs to `e`. It is linear in `e`, so by (3) the matrix `B` has norm at most 1. With the projection `P` onto the plane across `∇h`, `Σ_i |∇h×Be_i|^2 = |∇h|^2 |PB|^2 <= 2|∇h|^2`, so `tr C_S <= 8 cap S`. ∎

*Remark.* `u = ηb`, so (3) also says `|u(x)| <= 1 - h(x)` at every point: this field is nowhere longer than `e`. It is a trial field and not the elastic field.

*Other `α`, and which constants are sharp.* For `-1 < α <= 0` the Lemma on the page `what-can-decide-elastic-boundedness-proof` gives `(2(1+α)/(2+α)) cap S <= e·C_Se <= cap S`. For `α > 0` the constant `(4α+6)/(α+6)` of Theorem 5 is less than 4 and also less than the simple one, `1+α`, that comes from `∫(div w)^2 <= ∫|∇w|^2`. Now let `S` be a needle with half length 1 and radius `ε`. Lemma 2 of `unbounded-elastic-fields-for-alpha-near-minus-one-proof`, whose proof holds for every `α > -1` as it stands, says that `|log ε|C_S/(8π(α+1))` tends to a matrix with the eigenvalues `1/(2α+2)` along the needle and `1/(α+2)` across it. For `α = 0` this is `|log ε| cap S -> 4π`. So `e·C_Se/cap S` tends to 1 along the needle and to `(2α+2)/(α+2)` across it. Hence both bounds for `α <= 0` are sharp, and so is the lower bound for `α >= 0`. The upper constant for `α >= 0` can't be less than `(2α+2)/(α+2)`, which tends to 2 for `α -> ∞`. At `α = 0` this and the constant of Theorem 5 have the same value 1 and the same slope 1/2.

*Numbers.* For the unit ball (2) is `12/7 cap S`; the true value for `α -> ∞` is `3/2 cap S`. For a flat set and `e` normal to it `v = e·x`, and (2) is `2 cap S`, the true value. For ten clusters of 2 to 25 balls the right side of (2), calculated with an error of about 1 %, was between `1.49` and `1.86 cap S`, and `|b|` stayed below 1.

## 2. Seen from far

**Theorem 2.** *Let `α >= -(12-4√2)/7 = -0.90616...`, and let `S` be compact, of positive capacity. Then `S`, held fixed in space displaced by `e`, shortens the displacement at distant points: there is an `r_S` with `|U_S(x)e| < |e|` for all `|x| > r_S` and all `e != 0`.*

*Proof.* For `α <= 0` this is part of statement 2 on the page `what-can-decide-elastic-boundedness`. Let `α > 0`. By Theorem 1 the eigenvalues of `C_S` have a quotient of at most 4. A positive symmetric matrix whose eigenvalues have the quotient `q` turns a vector by at most the angle whose sine is `(q-1)/(q+1)`. So the angle between `e` and `C_Se` is at most `δ` with `sin δ = 3/5`. By the page `unbounded-elastic-fields-for-alpha-near-minus-one-proof`, `U_S(x)e = e - Φ(x)C_Se + O(|x|^{-2})`, and the matrix `Φ(x)` has the eigenvalues `2α+2` and `α+2` (twice), times a positive number. It turns a vector by at most `δ'` with `sin δ' = α/(3α+4) < 1/3`. As `(3/5)^2 + (1/3)^2 < 1`, we have `δ + δ' < π/2` and `e·Φ(x)C_Se > 0`. On the compact set of all directions of `x` and `e` this has a positive lower bound of the size `1/|x|`, so for large `|x|` the length falls. ∎

For `-1 < α < -0.90616...` thin needles lengthen the displacement, by the same pages. So the limit is exact.

## 3. Convex bodies: at most three times, on average twice

For convex `S` another field gives a better constant.

**Lemma 1.** *`∫(∂_e h)^2 dx <= (1/2) cap S` for every compact `S`.*

*Proof.* Let `S_t` be `S` stretched along `e` by a factor `t > 1`. The way back is a contraction, and contractions don't raise the capacity, so `cap S <= cap S_t`. The stretched `h` is a competitor for `S_t`, so `cap S_t <= tA + B/t` with `B = ∫(∂_e h)^2` and `A + B = cap S`. Hence `(t-1)A >= (1-1/t)B`, that is `A >= B/t`. Let `t -> 1`. ∎

**Theorem 3.** *Let `S` be convex, with smooth boundary, interior points and positive curvature. Let `F(x)` be the foot of the field line of `h` through `x`, the point where it leaves `S`, and `g(x) = e·F(x)`. Then for all `α >= 0`*

`e·C_S(α)e <= 4∫(∂_e h)^2 dx + ∫|∇h|^2|∇g|^2 dx <= 4∫(∂_e h)^2 dx + ∫(1 - (e·n)^2) dμ <= 3 cap S`,    (4)

*where `n` is the normal of `S`. The mean of `e·C_S(α)e` over all directions `e` is at most `2 cap S`.*

*Proof.* *Field lines.* Let 0 be inside `S`. `x·∇h` is harmonic outside `S`, negative on the boundary and 0 at infinity, so it is negative and `∇h` has no zero. All sets `{h >= t}` are convex (Gabriel; Lewis). So `F` is defined and smooth outside `S`, up to the boundary, and `∇g·∇h = 0`.

*Field lines only spread.* Move the points of a level surface inwards with speed `∇h/|∇h|^2`; this takes level surfaces to level surfaces. For a curve `γ` in one of them, `(1/2) d/dt |γ'|^2 = D^2h(γ',γ')/|∇h|^2`, since `∇h·γ' = 0`. This is `<= 0`, as the level sets are convex. So `F` makes no length on a level surface longer, and it is constant along `∇h`. Therefore `|∇g| <= |∇(e·y)|` taken along the boundary at the foot `y = F(x)`:

`|∇g(x)|^2 <= 1 - (e·n(F(x)))^2`, and `Σ_i |∇g_i|^2 <= 2` for three orthogonal directions `e_i`.    (5)

*The field.* Let `φ = e·x - g(x)`, the height of `x` above its foot, and

`w = he - φ∇h`.

On `S` we have `φ = 0` and `w = e`. Outside, `div w = ∂_e h - ∇φ·∇h = ∂_e h - ∂_e h + ∇g·∇h = 0`. At infinity `w = O(1/r)` and `∇w = O(1/r^2)`, since `|∇φ| <= 2`. So `w` may be used in (1).

*Its energy.* As in Theorem 1, `∫|∇w|^2 = ∫|curl w|^2`. Further `curl w = ∇h×e - ∇φ×∇h = ∇h×(2e - ∇g)`, and with `∇g·∇h = 0`

`∫|∇w|^2 = ∫|∇h|^2(4 - 4∂_e g + |∇g|^2) dx - 4∫(∂_e h)^2 dx`.    (6)

*The term with `∂_e g`.* The tensor `T_ij = h_ih_j - (1/2)δ_ij|∇h|^2` has divergence 0. The field `φe` is 0 on `S`, `T = O(r^{-4})` and `φ = O(r)`. So

`0 = ∫ T_ij ∂_j(φe_i) dx = ∫ ∂_e h ∇h·∇φ - (1/2)|∇h|^2∂_eφ dx = ∫(∂_e h)^2 - (1/2)|∇h|^2(1 - ∂_e g) dx`.

Hence `∫|∇h|^2∂_e g = cap S - 2∫(∂_e h)^2`. Put into (6), this gives the first inequality in (4).

*The rest.* The flux of `∇h` through a tube of field lines is constant, so `∫|∇h|^2 f(F(x)) dx = ∫_0^1 dh ∫f dμ = ∫f dμ`. With (5) this gives the second inequality, and with Lemma 1 the third. Summed over three orthogonal directions, (4) and (5) give `tr C_S <= 4 cap S + 2 cap S`. ∎

**Corollary.** *`C_S(α) <= 3 cap S` for every compact convex `S` and all `α >= 0`.*

*Proof.* `S` is the intersection of a falling sequence of bodies `K_j` as in Theorem 3, and `cap K_j -> cap S`. By (1), `C_S <= C_{K_j} <= 3 cap K_j`. ∎

*How good (4) is.* For a flat set and `e` normal to it `g` is constant and (4) says `2 cap S`, which is the true value for `α -> ∞`. For the unit ball the first bound in (4) is `14/9 cap S`, the true value for `α -> ∞` is `3/2 cap S`. For ten spheroids, from needle to disc, and both directions of `e`, calculated with the known formulas, the first bound was between 0 and 6 % above the true value and never above `2 cap S`.

## 4. Near a flat disc

In the limit `α -> ∞` let `C_S` be the minimum of `∫|∇w|^2` over fields with divergence 0. For flat sets and `e` normal to them `e·C_Se = 2 cap S`. We ask whether a change of a flat disc can raise `e·C_Se` above `2 cap`.

**Theorem 4.** *Let `D` be the closed unit disc, `e` normal to it, `γ` a smooth function on `D`, and `D_ε` the surface at height `εγ(x)` over `D`. Let `H` be the harmonic function on `D` that is equal to `γ` on the circle, `H = Re Σ c_m z^m`, and `γ_0 = γ - H`. Then for `ε -> 0`*

`2 cap D_ε - e·C_{D_ε}e = 256 ε^2 R(γ) + O(ε^3)`,  `R(γ) = (1/4)Q(γ_0) + Σ_{m>=1} (m+1)|c_m|^2/96`,

*`Q(γ) = ∬ μμ'(γ-γ')^2/(4π|x-y|^3) dxdy`, `μ(x) = (1-|x|^2)^{-1/2}/(2π)`. So `R(γ) > 0` unless `γ` is constant: near a flat disc `e·C_Se` stays below `2 cap S`.*

Here `μ` is normed to mass 1; `cap D = 8`. The edge of the disc needs care, because `μ` and the optimal forces are infinite there; all pairings below are between `H^{-1/2}` and `H^{1/2}` of the disc.

*Proof.* *Step 1, a formula for `R`.* By duality `1/(e·C_Se)` is the minimum of `<F,KF>` over forces `F` on `S` with `∫F·e = 1`, `K(x) = (1/(8π))(1/|x| + xx^T/|x|^3)`, and `1/(2 cap S)` is the minimum of `<ν,ν/(8π|x|)>` over charges of mass 1. Carry both to `D` by the projection. With `γ` continued to a smooth function of compact support in the plane, the kernels on `D_ε` are smooth in `ε` as operators from `H^{-1/2}` to `H^{1/2}`, and at `ε = 0` they are positive definite. So both minima are smooth in `ε`. At `ε = 0` they are equal, with `F = μe`. The terms of first order are 0, as a reflection in the plane shows. The second order of the difference is

`R = min_F ( Q(γ)/2 + <F,∇N[γμ]> + <F,KF> )`,    (7)

where `N[f] = f*1/(4π|x|)` and `F` runs through forces on `D` parallel to `D`. For the first term take `F = μe`: the kernels differ by `ε^2(γ-γ')^2/(8π|x-y|^3)`. For the second: the part of `K[μe]` parallel to the plane is `ε/(8π)∫μ'(x-y)(γ-γ')/|x-y|^3 dy = (ε/2)(∇N[γμ] - γ∇N[μ])`, and `N[μ] = 1/8` is constant on `D`. So on `D` the field `∇N[γμ]` is an integral of `μ'` with the kernel `(x-y)(γ-γ')/|x-y|^3`, which is of order -1. It therefore lies in `H^{1/2}` and depends continuously on `γ` in `C^2`. Forces normal to `D` enter in second order only by a positive square. So `R = Q/2 - T` with `T(γ) = -(1/2)<F_γ,∇N[γμ]>`, where `F_γ` on `D` solves `KF_γ = -(1/2)∇N[γμ]` on `D`. `Q` and `T` are quadratic forms. It is enough to treat polynomials `γ`: they are dense in `C^2(D)`, `Q` is continuous in `C^1`, and `T`, as a maximum over `F` of expressions that are continuous in `γ`, is at most the lower limit along a convergent sequence. For polynomials we shall find `T <= Q/3`. So this holds for differences of `γ` and polynomials too, and `T` is continuous.

*Step 2, `γ_0`.* Let `γ_0` be a polynomial that is 0 on the circle and `γ` any polynomial. `γ_0μ` is 0 on the edge like the root of the distance. For a point inside `D`, `p.v.∫(u(x)-u(y))/(2π|x-y|^3)dy = -2ΔN[u](x)`, by the symbols `|k|` and `1/(2|k|)`. For `u = μ` this is 0. So

`Q(γ_0,γ) = 2∫γ_0μ ( ∫μ'(γ-γ')/(4π|x-y|^3)dy ) dx = -2∫γ_0μ ΔN[γμ] dx`.    (8)

The inner integral, cut off at `|x-y| > δ`, is at most a constant times the inverse root of the distance to the edge, up to a logarithm, so the limit `δ -> 0` may be taken inside. The force `F = -∇(γ_0μ)` is integrable and lies in `H^{-1/2}`. It is a gradient in the whole plane, and `K` has the symbol `1/(4|k|)` on gradients, so `KF = -(1/2)∇N[γ_0μ]` everywhere. So `F = F_{γ_0}`, and for the bilinear form of `T`

`T(γ_0,γ) = (1/2)∫∇(γ_0μ)·∇N[γμ] = -(1/2)∫γ_0μ ΔN[γμ] = (1/4)Q(γ_0,γ)`.    (9)

*Step 3, `z^m`.* `N[z^mμ] = λ_mz^m` on `D` with `λ_m = √π Γ(m+1/2)/(8π m!)`. This is harmonic. So by (8) and (9) `Q(γ_0,H) = T(γ_0,H) = 0`, and `R(γ) = (1/2-1/4)Q(γ_0) + Q(H)/2 - T(H)`. Different `m` don't mix, by rotation. For complex functions let `Q` and `T` be the sum over real and imaginary part. We show

`Q(z^m) = m/8`,  `T(z^m) = (2m-1)/48`.    (10)

Then `Q/2 - T = (m+1)/48` for `z^m`, half of it for `Re c z^m` with `|c| = 1`, and the formula for `R` follows. Also `T <= (2/3)Q/2` in all cases, as promised.

*`T(z^m)`.* `∇N[z^mμ] = mλ_mz^{m-1}(1,i)`. Take `F = μz^{m-1}(1,i)`. In the components `F_± = F_1 ± iF_2` we have `F_+ = 0`. `K` has the symbol `1/(4|k|)` along `k` and `1/(2|k|)` across. So `(KF)_- = (3/4)N[F_-]`, and `(KF)_+` is a multiple of `e^{i(m+1)φ}∫_0^∞ k^{-1/2}J_{m-1/2}(k)J_{m+1}(kr)dk`, which is 0 for `r < 1` (Weber and Schafheitlin). Hence `KF = (3/4)λ_{m-1}F/μ` on `D`, the solution for `z^m` is `-(2mλ_m/(3λ_{m-1}))F`, and

`T(z^m) = (2m^2λ_m^2/(3λ_{m-1})) ∫μ|z|^{2m-2}dx`.

With `λ_m/λ_{m-1} = (2m-1)/(2m)` and `∫μ|z|^{2m-2} = √π (m-1)!/(2Γ(m+1/2))` this is `(2m-1)/48`.

*`Q(z^m)`.* Replace `|x-y|^{-3}` by `|x-y|^{s-3}`. The integral `Q_s` is analytic in `s` for `Re s > -1`, and for large `Re s` it may be multiplied out:

`Q_s = 2<|z|^{2m}μ, N_sμ> - 2<z^mμ, N_sz^mμ>`, `N_s = |x|^{s-3}/(4π)`,

with the symbol `τ_s|k|^{1-s}`, `τ_s -> -1/2` for `s -> 0`. The Fourier transform of `|z|^n e^{inφ}(1-|z|^2)^{q-1/2}` is, up to a factor of modulus 1, `2π 2^{q-1/2}Γ(q+1/2)k^{-q-1/2}J_{n+q+1/2}(k)`. So all terms are integrals of Weber and Schafheitlin,

`∫_0^∞ J_aJ_b k^{-λ}dk = Γ(λ)Γ((a+b-λ+1)/2) / ( 2^λ Γ((b-a+λ+1)/2)Γ((a+b+λ+1)/2)Γ((a-b+λ+1)/2) )`,

continued in `s`. The second term has `a = b = m+1/2`, `λ = s-1`, and tends to 0 like `Γ(s-1)/Γ(s/2)^2`. For the first write `|z|^{2m} = Σ_q (-1)^q C(m,q)(1-|z|^2)^q`; the term `q` has `a = q+1/2`, `b = 1/2`, `λ = q-1+s`. It tends to 0 for `q = 0`, for the same reason, and for `q >= 2`, because `1/Γ(s/2) -> 0` and the rest stays finite. For `q = 1`, `Γ(s)/Γ(s/2) -> 1/2`, and the integral over `k`, with the factors `Γ(q+1/2)Γ(1/2)2^{q-1}` of the transforms, tends to `π/4`. So `Q_0(z^m) = 2·(-1/2)·(-m)·2π·(1/(2π))^2·π/4 = m/8`. ∎

*Two checks.* For `γ = x_1` the surface is a tilted disc, stretched a little. The known values `16` and `32/3` of `C_D` normal and parallel to `D` give `2 cap - e·C_Se = (16-32/3)ε^2 = (16/3)ε^2`, and `256R = 256·2/96 = 16/3`. For `m = 2`, `|z^2-z'^2|^2 = |z-z'|^2|z+z'|^2` and `λ_0 = 1/8`, `λ_1 = 1/16`, `∫μ|z|^2 = 2/3` give `Q = 2(2/3)(1/8+1/16) = 1/4`, as in (10).

*Other changes.* A smooth family `S_ε` of surfaces that starts with `D` is a graph over a plane domain near `D`. For the plane domain itself the difference is 0. So the second order is the one of Theorem 4 with `γ` the normal part of the velocity.

## 5. A long tube pushed sideways

For a prolate spheroid with eccentricity `η` and `e` across the axis the known formulas give, with `ℓ = log((1+η)/(1-η))` and `α -> ∞`,

`2 cap S/(e·C_Se) = 1 + (2η - (1-η^2)ℓ)/(2η^2ℓ) > 1`,

and this tends to `1 + 1/ℓ` for `η -> 1`. So here the difference to `2 cap` isn't of second order in a change of shape, it is there from the start, a share `1/ℓ` of the whole, and it goes to 0 only as slowly as the logarithm of the slenderness.

## 6. A better constant for each material

This section is due to the first reader of these pages, who found the mixture of two fields below and with it both bounds for general `S`.

**Lemma 2.** *Let `w_0` be a field with divergence 0, `w_0 = e` on `S`, `w_0 -> 0` at infinity and `∫|∇w_0|^2 = K cap S`. Then `K >= 1`, and for `α > 0`*

`e·C_S(α)e <= (1 + (K-1)α/(2(K-1)+α)) cap S`.    (11)

*If there are such fields for three orthogonal directions `e`, and `M` is the mean of the three `K`, then the mean of `e·C_S(α)e` over all directions is at most `(1 + (M-1)α/(3(M-1)+α)) cap S`.*

*Proof.* `K >= 1` by (1). For `0 <= t <= 1` let `w_t = (1-t)he + tw_0`. It is `e` on `S`. As `w_0·e = 1 = h` on `S` and `h` is harmonic outside, `∫∇(he):∇w_0 = ∫∇h·∇(w_0·e) = cap S`. So

`∫|∇w_t|^2 = ((1-t)^2 + 2t(1-t) + Kt^2) cap S = (1 + (K-1)t^2) cap S`.

Further `div w_t = (1-t)∂_e h`, and `∫(∂_e h)^2 <= (1/2) cap S` by Lemma 1. So (1) gives

`e·C_S(α)e <= (1 + (K-1)t^2 + (α/2)(1-t)^2) cap S`.

The right side is smallest for `t = α/(2(K-1)+α)`, with the value in (11). For the mean take the same `t` for the three directions. The three integrals `∫(∂_e h)^2` add up to `cap S`, so `1/3` stands in place of `1/2` and `M` in place of `K`. The smallest value is now at `t = α/(3(M-1)+α)`. ∎

**Theorem 5.** *Let `S` be compact, of positive capacity, and `α >= 0`. Then*

`e·C_S(α)e <= ((4α+6)/(α+6)) cap S`,

*and the mean over all directions is at most `(1 + 5α/(3(α+5))) cap S`. For convex `S` the two constants can be replaced by `(3α+4)/(α+4)` and `(2α+3)/(α+3)`.*

*Proof.* The right sides in Lemma 2 grow with `K` and `M`. For smooth `S` the field of Theorem 1 has `K <= 4` and `M <= 8/3`. For convex `S` as in Theorem 3 its field has `K <= 3` and `M <= 2`. For all other `S` use a falling sequence of such sets, as before. For `α = 0` all four constants are 1, and `C_S(0) = cap S`. ∎

*The unit ball.* Here `∫(∂_e h)^2 = (1/3) cap S` for every `e`, and the best `w_0` has `K = 3/2`. The mixture then gives `3(α+1)/(2α+3)`, which is the true value.

*What is left to ask.* If for `α -> ∞` the constant 2 is enough for every `S`, so if there is always a `w_0` with `K <= 2`, then (11) gives `e·C_S(α)e <= ((2α+2)/(α+2)) cap S` for every `α >= 0`, and this is sharp, by the needles in Section 1. So the best constant for all materials is a question about the limit `α -> ∞` alone.
