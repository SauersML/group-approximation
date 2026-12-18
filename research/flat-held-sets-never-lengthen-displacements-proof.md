---
rg: 2
id: flat-held-sets-never-lengthen-displacements-proof
kind: route
title: "A weighted estimate in the plane, with the fundamental matrix as weight, proved by the Mellin transform"
target: flat-held-sets-never-lengthen-displacements
requires: []
---

`Lu = -Δu - α∇div u` in `R^3`, `α > -1`, `κ = α/(α+2)`, so `-1 < κ < 1`, and `κ >= 0` for `α >= 0`. `P` is the plane `x_1 = 0`; `e_n` and `e_t` are the parts of a vector `e` normal and parallel to `P`. `r = |x|`, and `x̂ = x/|x|`. The fundamental matrix of `L` is

`Φ(x) = ((α+2)/(8π(α+1))) (I + κ x̂x̂^T)/r`.

The way is that of V. Maz'ya and of G. Luo and V. Maz'ya: test the equation with the fundamental matrix times the solution. In space this works for `α` up to about 1.5, or, with other weights, up to 27.6. The point here is that for sets in a plane it works for all large `α`.

## 1. To the plane

In the plane, for vectors parallel to it, let

`A = |D|(I + κ D D^T/|D|^2)`, that is, the symbol `|k|(I + κ k̂k̂^T)`, and `K(x) = (1/(2π(1+κ))) (I + κ x̂x̂^T)/r`.

The transform of `1/(2πr)` is `1/|k|`, and that of `(I - x̂x̂^T)/(2πr)`, the second derivatives of `r/(2π)`, is `k̂k̂^T/|k|`. So the symbol of `K` is `|k|^{-1}(I - (κ/(1+κ)) k̂k̂^T)`, and `AK = δI`. As `1+κ = (2α+2)/(α+2)`, on `P` the matrix `Φ` is `K/2` for vectors parallel to `P`. For `x` in `P` it doesn't mix the normal direction with the others, and in the normal direction it is a multiple of `1/r`.

**Proposition 1.** *Let `α >= -0.86`. Let `f` be a vector field in `H^{-1/2}(R^2)` with compact support that doesn't contain 0, and `u = K*f`. Then `<f, K(x)u(x)> >= (1/2)|u(0)|^2`.*

`K(x)u(x)` is the product of the matrix and the vector at the same point. For `κ = 0` and one component this is the known scalar case: `∫ u|D|u/(2πr) >= u(0)^2/2`.

## 2. Proof of the Proposition

By density let `f` be smooth, with support in a ring round 0. Then `u` is smooth, `f = Au`, and `u = O(1/r)`. We write `B(u,v) = ∫ Au·Kv dx`, `b = u(0)`.

*Step 1: enough to show `B(v,v) >= 0` for `v` with `v(0) = 0`.* Let `χ(x) = ϑ(log r/L)` with `ϑ = 1` on `(-∞,1]` and `0` on `[2,∞)`, smooth. Put `v = u - bχ`. Then

`B(u,u) = B(v,v) + B(u,bχ) - B(bχ,bχ) + B(bχ,u)`.

For large `L` the second term is `∫ f·Kb = b·u(0) = |b|^2`. In the last one `|A(bχ)| <= C min(e^{-L}, 1/r)` and `|Ku| <= C/(r(1+r))`, so it tends to 0. The third: `B(bχ,bg)` for functions `χ`, `g` of `t = log r` doesn't change under dilations, so it is `|b|^2∫ g c(d/dt)χ dt` with a function `c` that is analytic near the line `Re ρ = 0` and grows at most linearly there. For `g = 1` it is `b·bχ(0)`. So `c(ρ) = -ρ + O(ρ^2)`, and with `g = χ`, `B(bχ,bχ)/|b|^2 = -∫χχ'dt + O(∫|χ'|^2dt) = 1/2 + O(1/L)`. So `B(u,u) >= |b|^2/2` follows from `B(v,v) >= 0`.

*Step 2: the matrices.* `v = O(r)` at 0 and `O(1/r)` at infinity, so `v` is an integral of the fields `r^{is}` times functions of the angle, `s` real. `A` commutes with rotations and with dilations, up to the degree. With `v_± = v_1 ± iv_2` let

`v_+ = a r^{is}e^{ipφ}`, `v_- = b r^{is}e^{iqφ}`, `p = m+1`, `q = m-1`.

Different `(m,s)` don't mix in `B`, and the measure is `r^{-1}r^{-1}r dr = dr/r`. A reflection exchanges `m` and `-m`. So we need for `m >= 0` and `s ≠ 0`: the matrix `H_m(s) = (X + X^*)/2`, `X = GT`, is `>= 0`. Here `T` is the matrix of `A` and `G` that of `2π(1+κ)rK`. Put `c = κ/2`, `z = is`. Then

`G = [[1+c, c],[c, 1+c]]`,

and by the formula `∫_0^∞ J_n(kr)r^{ρ+1}dr = 2^{ρ+1}k^{-ρ-2}Γ((n+ρ+2)/2)/Γ((n-ρ)/2)`, with `ε_n = Γ((n+z)/2)/Γ((n-z)/2)`, a number of modulus 1, `|D|` multiplies `r^{z}e^{inφ}` for `n >= 0` by `(n+z)ε_n/ε_{n+1}` and `1/r`.

`m = 0`: `A` keeps radial fields and fields along the circles apart. `H_0` has the eigenvalues `(1+κ)^2ReT_1` and `ReT_1`, `T_1 = (1+z)ε_1/ε_2`. Both are positive by (4) below.

`m >= 1`: put `θ = ε_{m-1}/ε_m`. With `ε_{n+2} = ε_n(n+z)/(n-z)` all four entries of `T` get the factor `θ`, and

`T = θ [[ (1+c)(p+z)νλ, -c(q+z)λ ],[ -c(p+z)ν, (1+c)(q+z) ]]`, `λ = (m-z)/(m+z)`, `ν = (q+z)/(q-z)`.

The minus signs come from `i^{2}`, the difference of the phases of `J_p` and `J_q`. Let `γ = (p+z)ν`, `δ = q+z`, `A_0 = 1+κ`, `B_0 = 1+κ+κ^2/2`, `C_0 = κ+κ^2/2`. Then `B_0^2 - C_0^2 = A_0^2`, and multiplying out

`X = (θ/(m+z)) [[ A_0m - B_0z, C_0z ],[ -C_0z, A_0m + B_0z ]] diag(γ,δ)`.    (1)

*Step 3: the determinant.* Let `N = m^2+s^2`, `Π = |p+z||q+z|`, `a_k = arctan(s/k)`, `a_0 = π/2`, all for `s > 0`, and

`Σ = 2 arg θ - 2a_m + 3a_{m-1} + a_{m+1}`.

*Then*

`det H_m(s) = (1/(2N)) [ (1+κ)^2 ( (N^2+Π^2-1)/2 + NΠ cos Σ ) - (κ^4/2)m^2s^2 ]`.    (2)

To see this, divide by `diag(γ,δ)` from the right and by its adjoint from the left. With `ω = θ/((m+z)(q-z))` and `ζ = (q+z)/(p-z)` what is left is the Hermitian matrix with the entries

`Re[ωζ(A_0m - B_0z)]`, `Re[ω(A_0m + B_0z)]`, and `(1/2)C_0z(ωζ + ω̄)` off the diagonal.

Write `ωζ = R_1e^{iβ_1}`, `ω = R_2e^{iβ_2}`, `A_0m + iB_0s = De^{iτ}`. Then `β_1+β_2 = Σ` up to multiples of `2π`, `R_1/R_2 = |q+z|/|p+z|`, and the determinant is

`R_1R_2 { (D^2/2)[cos Σ + cos(β_1-β_2-2τ)] - (C_0^2s^2/4)[R_1/R_2 + R_2/R_1 + 2cos Σ] }`.

Here `D^2 - C_0^2s^2 = A_0^2N`. Further `β_1-β_2` is the argument of `(q+z)(p+z) = m^2-1-s^2+2ims`, so `ΠD^2cos(β_1-β_2-2τ) = (A_0^2m^2-B_0^2s^2)(m^2-1-s^2) + 4A_0B_0m^2s^2`, and `Π(R_1/R_2+R_2/R_1) = 2(N+1)`. The sum is

`(R_1R_2/(2Π)) { A_0^2NΠcos Σ + A_0^2(m^4-m^2+s^2+s^4) + 2B_0(2A_0-B_0)m^2s^2 }`,

and `B_0(2A_0-B_0) = A_0^2 - κ^4/4`, `N^2-m^2+s^2 = (N^2+Π^2-1)/2`. With `|γδ|^2R_1R_2 = Π/N` this is (2).

*Step 4: the angle. For `m >= 1` and `s > 0`: `-π/2 <= Σ <= π/2`.* Let `F(x) = arg Γ(x+is/2)`, continuous in `s` and 0 for `s = 0+`, `x > 0`. Then `F(x+1) - F(x) = arctan(s/(2x))`, and `F` is concave in `x`, as `F'' = Im ψ'(x+is/2) < 0`. So `g(x) = F(x+1/2) - F(x)` falls, and `g(x) + g(x+1/2) = arctan(s/(2x))`. For `x = n/2`, `n >= 0` (for `n = 0` as a limit, with `a_0 = π/2`):

`a_n/2 <= g(n/2) <= a_n - a_{n+1}/2`.    (3)

The left side holds because `g(n/2)` is the larger one of two numbers with the sum `a_n`, the right one because `g((n+1)/2) >= a_{n+1}/2`. Now `arg θ = -2g((m-1)/2)`. So `Σ <= a_{m-1} - 2a_m + a_{m+1} <= a_{m-1} <= π/2` and `Σ >= -a_{m-1} + a_{m+1} >= -π/2`.

In the same way `(n+z)ε_n/ε_{n+1}` has the argument `a_n - 2g(n/2)`, which lies between `-(a_n-a_{n+1})` and 0. So

`Re[(n+z)ε_n/ε_{n+1}] > 0` for `n >= 0`, `s > 0`.    (4)

*Step 5: the end.* By Step 4 `cos Σ >= 0`. So `H_m(s)` has a positive determinant if `(1+κ)^2(N^2-m^2+s^2) > (κ^4/2)m^2s^2`. For `m = 1` the bracket on the left is `3s^2+s^4`; for `m >= 2` it is at least `(3/4)N^2 >= 3m^2s^2`. So `κ^4 <= 6(1+κ)^2` is enough, or `κ^2 <= √6(1+κ)`: this holds for `-0.7626 <= κ <= 3.2`, so for all `α >= -0.8653`. On the way from 0 to `κ` the determinant stays positive, and for `κ = 0` the matrix `H_m(s)` is diagonal with positive entries, by (4). So `H_m(s) > 0`. For `s < 0` take complex conjugates. ∎

*How far the weight reaches.* For `m = 1`, `s -> 0` the bracket in (2) is `s^2((1+κ)^2·8 log 2 - κ^4/2)` up to higher order. So for `κ^2 > 4(log 2)^{1/2}(1+κ)`, that is for `α < -0.8921...`, some `H_1(s)` isn't positive. Then there is a smooth `v` with support in a ring and `B(v,v) < 0`. Cut `Av` off near 0 and near infinity, and let the cut go away: `u(0)` tends to `v(0) = 0` and the form to `B(v,v)`. So the Proposition is false there.

## 3. The theorem in the plane

**Theorem 1.** *Let `α >= -0.86`, `S` a compact subset of `P` of positive capacity, `e` a vector, and `U` the displacement with `LU = 0` outside `S`, `U = 0` on `S`, `U -> e` at infinity. Then `|U(z)| <= |e|` for every `z` in `P` outside `S`.*

*Proof.* `w = e - U` is `Φ*F` with a force `F` on `S`, in `H^{-1/2}(P)`, and `w = e` on `S` up to capacity zero. Let `z = 0`.

*Normal part.* On `P` `w_n` is a multiple of `F_n*(1/r)`. It is `e_n` on `S`, so it is `h e_n` with the potential `h` of `S`, and `U_n = (1-h)e_n` on `P`.

*Parallel part.* `w_t = K*(F_t/2)` on `P`. The Proposition gives `(1/2)|w_t(0)|^2 <= <F_t/2, K(x)w_t(x)> = <F_t/2, K(x)e_t> = e_t·w_t(0)`, because `w_t = e_t` on `S` and `K(-x) = K(x)`. (Near `S` the field `e - w = U` is a limit in `H^1` of fields that are 0 near `S`, also after multiplication with `Φ` and a cut-off function that is 0 near the point 0, and `F` lives on `S`. So the pairing of `F` with it is 0.) So `|U_t(0)|^2 = |e_t|^2 - 2e_t·w_t(0) + |w_t(0)|^2 <= |e_t|^2`.

Together `|U(0)|^2 <= |e_n|^2 + |e_t|^2`. ∎

**Addition.** *At all points of space `|U| <= (1+2κ)^{1/2}|e| <= √3|e|` if `α >= 0`, and `|U| <= 2|e|` if `-0.86 <= α < 0`.*

*Proof.* In the half-space `x_1 > 0` the solution with bounded values `g` on `P` is

`U(x) = ∫ (x_1/(2πρ^3)) [(1-κ)I + 3κ ρ̂ρ̂^T] g(y)dy`, `ρ = x - y`.    (5)

Indeed, if `V` is the harmonic extension of `g` and `Ψ` the harmonic function with `∂_1Ψ = div V`, then `V - κx_1∇Ψ` solves the equation, and this is (5): it is linear in `κ`, for `κ = 0` it is Poisson's formula and for `κ = 1` the known kernel `3x_1ρρ^T/(2πρ^5)`. The kernel `Q` has the integral `I`. For `κ >= 0` it is positive semidefinite, so for a unit vector `f` `|f·∫Qg|^2 <= ∫f·Qf ∫g·Qg <= sup|g|^2 ∫(1+2κ)x_1/(2πρ^3)dy = (1+2κ)sup|g|^2`. For `κ < 0` the norm of `(1-κ)I + 3κρ̂ρ̂^T` is `1-κ < 2`. By Theorem 1 `|g| <= |e|`. ∎

## 4. A flat piece of boundary

**Theorem 2.** *For every `α >= -0.86` there is a number `C` with this property. Let `z` be a point of the plane `P`, `B` the ball of radius `R` round `z`, and `S` a closed set with `S ∩ B` contained in `P`. Let `u` be in `H^1(B)`, `u = 0` on `S ∩ B`, and `Lu = 0` in `B` outside `S`. Then `|u(y)|^2 <= C` times the mean of `|u|^2` over `B`, for all `y` outside `S` with `|y-z| < R/8`.*

*Proof.* Let `R = 1`, and `M` the norm of `u` in `L^2(B)`. *(a) `y` in `P`.* The ball of radius `1/2` round `y` lies in `B`. We take `y` as the new 0 and stretch lengths by 2, so `u` lives in the unit ball. Let `χ` be a cut-off function, 1 for `|x| < 1/2` and 0 for `|x| > 3/4`, `v = χu` and `S' = S ∩ {|x| <= 3/4}`. Then `Lv = f - F` in `R^3`, where `f` is in `L^2`, lives in `1/2 <= |x| <= 3/4` and consists of terms with a derivative of `χ`, and `F` is in `H^{-1}` and lives on `S'`. By Caccioppoli's inequality, which holds because `u = 0` on `S`, the norms of `∇v`, `f` and `F` are at most `CM`. Let `g = Φ*f` and `w = g - v = Φ*F`. As `F` is in `H^{-1}` and lives in a plane, it is a density in `H^{-1/2}(P)`. Its support doesn't contain 0. `w = g` on `S'`. The Proposition, for the normal part with `κ = 0`, gives

`(1/2)|w(0)|^2 <= <F, Φ(x)w(x)> = <F, Φ(x)g(x)> = g(0)·w(0) + <F, χ_1(x)Φ(x)(g(x)-g(0))>`,

`χ_1` a cut-off function that is 1 on `S'`. Near 0 `g` is smooth, with `|g(0)|` and `|∇g|` at most `CM` for `|x| < 1/4`. So the function in the last pairing has a gradient of size `CM/|x|` there and is in `H^1` with norm at most `CM`. So `(1/2)|w(0)|^2 <= CM|w(0)| + CM^2`, `|w(0)| <= CM`, and `|u(0)| = |g(0)-w(0)| <= CM`.

*(b) `y` outside `P`,* say `y_1 > 0`. By (a) `|u| <= CM` on `P` at distance less than `1/4` from `z`, outside `S`, and `u = 0` on `S`. Let `v_1` be the field (5) for `g = χ_2u`, `χ_2` a cut-off function in `P` that is 1 for distance less than `3/16`. Then `|v_1| <= CM`, and `u - v_1` is a solution in a half ball that is 0 on its flat side. Such solutions are smooth up to the flat side, with bounds by their mean square. ∎

**Corollary.** *Let `D` be a bounded domain with smooth boundary, `S` a compact set in `D` that lies in a plane, and `u` in `H^1_0(D∖S)` a solution of `Lu = f`, `f` smooth with compact support in `D∖S`. Then `u` is bounded, for every `α >= -0.86`.*

*Proof.* Near points of `S` this is Theorem 2 in a ball that avoids the support of `f`; near the other points of the boundary and inside it is classical. `S` is compact. ∎

## 5. Checks by calculation

- (2) against the matrices `H_m(s)`, computed from Gamma functions, for `m = 1..8`, 360 values of `s` and `κ = -0.7, 0, 0.4, 1, 2`: equal up to `10^{-11}`. The smallest and largest `Σ` were `-1.5695` and `0.0000`.
- The lower end of the range where all `H_m(s)` are positive: `κ = -0.80528` by calculation, and `κ^2/(1+κ) = 4(log 2)^{1/2}` gives the same number.
- The Proposition itself for 36 random fields on a grid, without the Mellin transform: `B(u,u) >= 0.97|u(0)|^2`.
- The theorem for 42 random flat sets made of square cells, `κ = 1, 0.5, -0.7`: `|U| <= 0.91|e|` at the points tried, in the plane and outside it.
- The reader's own program: the largest value of `(1/2)|u(0)|^2/<f,K(x)u(x)>` over all `f` on a polar grid at once. It was 0.75 to 0.76 for `κ = 1, 0.5, 0, -0.5` and 0.853 for `κ = -0.7544`; the Proposition allows 1.

None of this is part of the proof.
