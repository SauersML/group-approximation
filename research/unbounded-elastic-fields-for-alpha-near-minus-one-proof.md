---
rg: 2
id: unbounded-elastic-fields-for-alpha-near-minus-one-proof
kind: route
title: "A thin needle that is held fixed turns the force, the field it causes turns the displacement again; for alpha < -(12 - 4 sqrt2)/7 the two turns together exceed 90 degrees, so the needle amplifies, and turned copies at smaller and smaller scales amplify without bound"
target: unbounded-elastic-fields-for-alpha-near-minus-one
requires: []
artifacts: []
---

## The reason

Hold a small body fixed in elastic space that is displaced by `e`. The force on the body is `Ce` with a positive matrix `C`, and at distance the displacement falls by `Φ(θ)Ce`. Both matrices are positive, but their product needn't be: each of them turns vectors, and if both turn in the same sense by more than 45 degrees, `e·ΦCe` is negative. Then the displacement at that place gets longer. For `α` near -1 both matrices are very uneven, `C` if the body is a needle.

Once one body amplifies at one point, put a small turned copy round this point. The large body doesn't notice the small one, and the small one sees a constant field, which it amplifies again. And so on.

*Where to look for an error first:* Lemma 1, and the upper bound in Lemma 2.

## Notation

`Lu = -Δu - α∇div u` in `R^3`, `-1 < α < 0` from Section 2 on. `A(u,v) = ∫ Du:Dv + α div u div v`; it is positive, `A(u,u) >= min(1,1+α)|Du|_2^2`. `Φ(x) = (c/r)Φ̂(θ)`, `Φ̂(θ) = (α+2)1 + αθθ^T`, `c = 1/(8π(α+1))`, `r = |x|`, `θ = x/r`, is the fundamental matrix. `B_s` is the ball of radius `s` round 0.

The system is strongly elliptic for every `α > -1`. An elastic material with positive energy density has `α > 1/3`; the values of Section 2 would be a Poisson ratio between 1 and 1.052, which no material has.

For a compact set `S` and a vector `e` let `u = U_S e` be the field with `u = 0` on `S`, `Lu = 0` outside `S`, `u -> e` at infinity. That is, `u = e - w`, where `w` minimises `A(w,w)` among the fields with `Dw` in `L^2`, `w` in `L^6` and `w = e` on `S` (`w - e` times any cut-off is a limit of smooth fields that vanish near `S`). `e·C_S e' = A(w_e, w_{e'})` defines the symmetric matrix `C_S`. `w = Φ * F`, where `F` lives on `S` and has total force `C_S e`. So for `x -> ∞`

`U_S(x)e = e - Φ(x)C_S e + O(|x|^{-2})`.    (0)

For `S` in `B_1` we have `|w(x)| <= C/|x|` for `|x| >= 2`, with one `C` for all `S`: compare with one fixed field that is `e` on `B_1`, then write `w` times a cut-off that changes only in `1 < |x| < 2` as `Φ` convolved with a bounded field. For a rotation `R` and `ε > 0`: `U_{εRS}(x) = R U_S(R^{-1}x/ε) R^{-1}`.

## 1. One body that amplifies is enough

**Theorem 1.** *Let `α > -1`. Suppose there are a compact set `S`, a vector `e` and a point `p` outside `S` with `|U_S(p)e| > |e|`. Then there are a bounded open set `Ω` and a smooth `f` with compact support in `Ω` for which the solution `v` in `W_0^{1,2}(Ω)` of `Lv = f` is unbounded.*

**Lemma 1.** *Let `S_1` be compact without 0, `a = U_{S_1}(0)e`, `T` a compact subset of `B_1`, `u = U_{S_1 ∪ εT}e`. As `ε -> 0`,*
1. *`u(x) -> a` for `|x| = √ε`, uniformly in `x` and in `T`;*
2. *if 0 is not in `T`, then `u(0) -> U_T(0)a`.*

*Proof.* Let `u_1 = U_{S_1}e`, `W(x) = a - U_T(x/ε)a`, `z = u - (u_1 - W)`. Then `|W(x)| <= Cε/|x|` for `|x| >= 2ε`. `z` tends to 0 at infinity, `Lz = 0` outside `S_1 ∪ εT`, `z = W` on `S_1`, `z = a - u_1` on `εT`. So `A(z,z)` is at most `A` of any field with these values. Take `W` times a cut-off near `S_1`, with energy `O(ε^2)`, plus `a - u_1` times a cut-off that is 1 on `B_ε` and 0 outside `B_{2ε}`; as `a - u_1` is smooth near 0 and vanishes at 0, this has energy `O(ε^3)`. So `|z|_6 <= C|Dz|_2 <= Cε`.

In a ball of radius `ρ` in which `Lz = 0` we have `|z| <= Cρ^{-1/2}|z|_6` at the centre. For 1 take `ρ = √ε/2`: `|z(x)| <= Cε^{3/4}`, `|W(x)| <= C√ε`, and `u_1(x) -> a`. For 2 take `ρ = ε dist(0,T)`: `|z(0)| <= C_T ε^{1/2}`, and `u_1(0) - W(0) = U_T(0)a`. ∎

*Proof of Theorem 1.* By translation and scaling let `p = 0`, `S` in `B_1`, `|e| = 1`, and let `q = |U_S(0)e| > 1`. Put `S_0 = S`. Given a compact set `S_k` in `B_1` without 0 and `a_k = U_{S_k}(0)e != 0`, let `R_k` be a rotation with `R_k e = a_k/|a_k|`, and `S_{k+1} = S_k ∪ ε_k R_k S`. By part 2, `a_{k+1}` tends to `|a_k| R_k U_S(0)e` as `ε_k -> 0`, a vector of length `q|a_k|`. So for small `ε_k`

`|a_{k+1}| >= ((1+q)/2) |a_k|`.

By part 1 we can take `ε_k` also so small that `|U_{S_k ∪ T'}(x)e - a_k| <= 1` for `|x| = √ε_k` and every compact `T'` in `ε_k B_1`, that `2√ε_k` is less than the distance of 0 to `S_k`, and that `ε_{k+1} <= ε_k/4`.

Let `S_∞` be the union of all `S_k` and `{0}`. It is compact, and `S_∞ = S_k ∪ T'` with `T'` in `ε_k B_1`. So `u = U_{S_∞}e` satisfies `|u(x)| >= |a_k| - 1` for `|x| = √ε_k`. Since `|a_k| -> ∞`, `u` is unbounded near 0.

Let `η` be smooth, 1 on `B_2` and 0 outside `B_3`, `Ω = B_4 \ S_∞`, `v = ηu`. Then `v` is in `W_0^{1,2}(Ω)` and unbounded, and `f = Lv` is smooth with support in the ring `2 <= |x| <= 3`. ∎

**Addition.** *Under the same assumption `Ω`, `f`, `v` can be chosen so that moreover `v` is in `W_0^{1,q}(Ω)` for every `q < 3`. And there are bounded open sets `Ω_k` with smooth boundary and `v_k` in `W_0^{1,2}(Ω_k)` with `sup|v_k| -> ∞`, while `sup|Lv_k|` and, for every `q < 3`, `|Dv_k|_q` stay bounded.*

*Proof.* `U_{S'}(p)e` tends to `U_S(p)e` if `S'` shrinks to `S`, so we may take `S` to be the closure of a smooth open set. Then all `S_k` are of this kind. Let `u_k = U_{S_k}e`, `Ω_k = B_4 \ S_k`, `v_k = ηu_k`, `q_k = 3 - 1/(k+2)`. Then `v_k(0) = a_k`, and `Lv_k` and `u_k Dη` are bounded uniformly in `k`, as all `S_k` lie in `B_1`. We show that `ε_k` can be taken so small that

`|D(u_{k+1} - u_k)|_{L^{q_k}(B_4)} <= 2^{-k}`  and  `|D(U_{S_∞}e - u_k)|_2 <= 2^{-k}`.    (4)

By the first part and Hölder's inequality in `B_4`, `ηDu_k` is a Cauchy sequence in `L^q` for every `q < 3`. So is `u_k Dη`, as by the second part and Sobolev's inequality `u_{k+1} - u_k` is at most `C2^{-k}` in `L^6`. By the second part the limit of `Dv_k` is `Dv`, with `v = ηU_{S_∞}e` as in the proof of Theorem 1. This proves the statements on `Dv` and on `v_k`.

`v` is in `W_0^{1,q}(Ω)`: this is clear for `q <= 2`. Let `2 < q < 3`, and let `χ` be 0 on `B_ρ` and 1 outside `B_{2ρ}`, `|Dχ| <= C/ρ`. Only finitely many of the bodies that make up `S_∞` meet the set where `χ != 0`; they are smooth and `v = 0` on them. So `χv` is in `W_0^{1,q}(Ω)`. And `|vDχ|_q <= |v|_{L^{3q/(3-q)}(B_{2ρ})} |Dχ|_3 -> 0` for `ρ -> 0`, since `v` is in `L^{3q/(3-q)}` by Sobolev's inequality.

The second part of (4): `S_∞ = S_k ∪ ε_k T` with a compact `T` in `B_1`, and with `S_k` for `S_1` in Lemma 1 the change is `z - W`, `|Dz|_2 <= Cε_k`, `|DW|_2 = ε_k^{1/2}|DU_T a_k|_2 <= Cε_k^{1/2}`, where `C` depends on `S_k` but not on `T`.

The first part: here `T = R_k S`. Write `S_1`, `ε`, `a`, `u_1`, `q_1` for `S_k`, `ε_k`, `a_k`, `u_k`, `q_k`, so `2 < q_1 < 3`. Again the change is `z - W`.
- `|DW|_{q_1} = ε^{3/q_1 - 1}|DU_T a|_{q_1}`, finite as `|DU_T a| = O(|x|^{-2})` and `U_T` is smooth up to `∂T`. It tends to 0 because `q_1 < 3`.
- `z` in `B_{2ε}`: `|z| <= Cε^{1/2}` on `2ε <= |x| <= 4ε`, and the values on `εT` are `a - u_1`, of size `ε` with bounded derivatives. By regularity up to the smooth boundary, on the scale `ε`, `|Dz| <= Cε^{-1/2}` there. This gives `O(ε^{3-q_1/2})` for the integral of `|Dz|^{q_1}`.
- `z` for `2ε <= |x| <= δ`, where `2δ` is the distance of 0 to `S_1`: `|Dz(x)| <= C|x|^{-3/2}ε`, with integral `O(ε^{q_1} ε^{3-3q_1/2}) = O(ε^{3-q_1/2})`.
- In the rest of `B_4`: `|Dz| <= C_{S_1} ε`, near `S_1` by regularity up to the boundary. ∎

## 2. A needle

Let `n` be a unit vector and `K_ε` the set of all `x` with `|x·n| <= 1` whose distance from the axis `Rn` is at most `ε`.

**Lemma 2.** *`c|log ε| C_{K_ε} -> Φ̂(n)^{-1}` as `ε -> 0`.*

*Proof.* For `L >= 1` let `K_{ε,L}` be the same set with `|x·n| <= L`, and `u_F` the field of the force `f`, spread evenly over `K_{ε,L}`. For `x` with distance at most `2ε` from the axis and `|x·n| <= L' < L`,

`u_F(x) = (c/L)( |log ε| Φ̂(n) + O(1) )f`,  `|Du_F(x)| <= C|f|/ε`,    (1)

with constants that depend on `L`, `L'`. For `∫_{-L}^{L} Φ(y - tn)dt`, where `|y| = O(ε)` up to a shift along `n`, is `2c log(1/|y^⊥|)Φ̂(n) + O(1)`: the parts of `(y-tn)(y-tn)^T/|y-tn|^3` other than `nn^T` have a bounded integral. And the mean of `log(1/|y^⊥|)` over the disc of radius `ε` is `|log ε| + O(1)`. As `f·Φf >= 0`, the energy is

`A(u_F,u_F) = ∫ F·u_F <= (c/L)( |log ε| f·Φ̂(n)f + C|f|^2 )`    (2)

(near the ends a part of the segment is missing, which makes the integral smaller).

*From below.* Let `L = 1`, and `w = e` on `K_ε`. Then `(f·e)^2 = A(u_F,w)^2 <= A(u_F,u_F)A(w,w)`. With `f = Φ̂(n)^{-1}e` and (2): `e·C_{K_ε}e >= (1-o(1)) e·Φ̂(n)^{-1}e/(c|log ε|)`.

*From above.* Let `L > 1` and `f = (L/(c|log ε|))Φ̂(n)^{-1}e`. By (1), `b = e - u_F` satisfies `|b| <= C/|log ε|` and `|Db| <= C/(ε|log ε|)` at distance at most `ε` from `K_ε`. Let `ζ` be 1 on `K_ε` and 0 at distance more than `ε` from it, `|Dζ| <= C/ε`. Then `w = u_F + ζb` is `e` on `K_ε`, and `A(ζb,ζb) <= C ε^2/(ε|log ε|)^2 = C/|log ε|^2`. By (2), `A(u_F,u_F) <= L e·Φ̂(n)^{-1}e/(c|log ε|) + C/|log ε|^2`. By Cauchy and Schwarz `|A(u_F,ζb)| <= C|log ε|^{-3/2}`. So `limsup c|log ε| e·C_{K_ε}e <= L e·Φ̂(n)^{-1}e`, for every `L > 1`. ∎

**Theorem 2.** *Let `-1 < α < α_0`, `α_0 = -(12-4√2)/7 = -0.90616...`. Then there are a compact set `S`, a vector `e` and a point `p` outside `S` with `|U_S(p)e| > |e|`.*

*Proof.* Let `K` be a compact set and `S = x_0 + ρK`, `x_0 != 0`, `θ = x_0/|x_0|`. By (0), and since `C_{ρK} = ρC_K`, `Φ(-x_0) = Φ(x_0)`,

`|U_S(0)e|^2 = |e|^2 - 2ρ (c/|x_0|) e·Φ̂(θ)C_K e + O(ρ^2)`.

So it is enough to find `K`, `θ`, `e` with `e·Φ̂(θ)C_K e < 0`. By Lemma 2 this is so for a needle `K_ε` with small `ε` if there are unit vectors `θ`, `n` and a vector `e` with

`e·Φ̂(θ)Φ̂(n)^{-1}e < 0`.    (3)

Let `κ = (α+2)/(2α+2) > 1`. `M = (α+2)Φ̂(n)^{-1}` multiplies `n` by `κ` and leaves `n^⊥` as it is. `N = Φ̂(θ)/(α+2)` multiplies `θ` by `1/κ` and leaves `θ^⊥` as it is. Work in a plane. Let `e` have the angle `arctan √κ` with `n`. Then `Me` has the angle `arctan(1/√κ)` with `n`: `M` turns `e` towards `n` by the angle

`δ = arctan √κ - arctan(1/√κ)`,  `tan δ = (κ-1)/(2√κ)`.

Choose `θ` on the side of `n`, seen from `e`, with angle `arctan(1/√κ)` between `e` and `θ`. Then `N` turns `e` away from `θ`, to the angle `arctan √κ`, that is by `δ` in the other sense. So the angle between `Ne` and `Me` is `2δ`, and `e·NMe = Ne·Me < 0` if `δ > 45°`. This means `κ - 1 > 2√κ`, or `κ > 3+2√2`, or `α < α_0`. ∎

## 3. Together

For `-1 < α < α_0`, Theorem 2 gives the body that Theorem 1 needs. So there are a bounded open set `Ω` and a smooth force with compact support in it for which the solution `v` in `W_0^{1,2}(Ω)` is unbounded, although `Dv` is in `L^q` for every `q < 3`. It is also in `W_0^{1,q}(Ω)`. The inequality

`sup|u| <= C |Lu|_p^{1/2} |Du|_q^{1/2}`,  `1 < q < 3`, `p = q/(q-1)`,

therefore fails in this one `Ω` for every such `q` and every `C`. `Ω` is connected: for the needle one can take a smooth convex body, so outside each ball `B_{√ε_k}`, whose surface doesn't meet `S_∞`, only finitely many disjoint convex bodies are taken out. For bounded open sets with smooth boundary the Addition shows that no constant `C` serves for all of them together.

*A check in numbers.* For a held spheroid with half axes `1, ε, ε` the field has a closed form up to one integral: let `P(x)` be `Φ` integrated against the image of the uniform measure on the sphere; `P` is constant inside, and `U(x) = 1 - P(x)P(0)^{-1}`. The largest value of `|U(x)|` on a grid of points is

| `α` | `ε = 10^{-2}` | `ε = 10^{-4}` |
|---|---|---|
| -0.99 | 1.018 | 1.040 |
| -0.98 | 1.011 | 1.023 |
| -0.96 | 1.0013 | 1.0072 |
| -0.94 | | 1.0008 |
| -0.92 | | below 1 |

`|log ε|` is the large number in Lemma 2, so the closer `α` is to `α_0`, the thinner the needle has to be. This is no part of the proof.
