---
rg: 2
id: a-deck-mixes-abruptly-from-degree-sixty-five-on-proof
kind: route
title: "The entropy of a card among the others and the energy bound from stars of partners meet in five blocks of degrees, the last of them infinite"
target: a-full-deck-mixes-abruptly-from-degree-sixty-five-on
requires: [a-deck-with-a-fixed-share-of-blanks-has-cutoff, a-deck-with-blanks-on-random-regular-graphs-has-cutoff, a-full-deck-mixes-abruptly-from-degree-five-hundred-on, k-cards-cost-a-twentieth-of-k-free-cards-on-every-network, stars-of-partners-bound-the-energy-of-a-full-deck]
---

**Setting.** `d >= 65` is fixed, `P = 1/d` on the links of a connected `d`-regular graph with `N` places, and `N -> infinity`. All eigenvalues of `P` except one eigenvalue 1 are at most `μ + o(1)`, `μ = 2 sqrt(d-1)/d`. Nothing is asked of the smallest eigenvalue. `λ_2 = 1-μ` is the gap of one card up to `o(1)`; it cannot be larger, by Alon and Boppana. The terms `o(1)` are left out below; all inequalities that matter are strict. Layer `k` consists of the shapes with `k` boxes below the first row, and `v = 1-k/N`. Let

    h_1 = ((d-2)/d) log(d-1),        u_c = 2λ_2/h_1.

We quote:

* **[D]**, `a-deck-with-a-fixed-share-of-blanks-cutoff-proof`, sections 1 to 4, 6 and 7.
* **[F]**, `a-deck-mixes-abruptly-from-degree-five-hundred-on-proof`, sections 1 to 3. They hold for every `d >= 3`. They use only the gap, the regular tree, and that most places have a tree around them. The condition there on negative eigenvalues is needed for the energy bounds in its section 4 only, and these are not used here.
* **[S]**, `stars-of-partners-bound-the-energy-of-a-full-deck`, Theorem 2: for fixed `0 < a <= 1/2` and `b > 0`, on every layer,

      L  >=  C(v) λ_2 N - o(N),        C(v) = (1/2) (1 - c - κ) / (1 + λ_2 abd c),        c = r + v(1-r),   κ = (μ/λ_2) a/(1-a),

  where `r` is the mean of `(1+b)/(1+b+bm)` for a binomial `m` with `d` trials and chance `a`.
* **[T]**, `k-cards-cost-a-twentieth-of-k-free-cards-on-every-network`: `L >= kλ_2/20` on layer `k`.

## 1. The condition

By [F], section 3, with the rate `ρ(u) = min(2λ_2, u h_1)`, what the cards lack after the first half of the time adds up, for `k = (1-v)N` cards, to `θ(v)N log N` with

    θ(v) = integral over [v,1] of (1 - ρ(u)/(2λ_2)) du  =  (u_c-v)²/(2u_c)   for v <= u_c,        θ(v) = 0   for v >= u_c.

In the second half layer `k` falls in the squared norm by the factor `N^{-(1+δ)L_k/λ_2}`, where `L_k` is a lower bound of `L` there. As in [F], section 5, all layers `k >= ρ_0 N` disappear if `θ(v)N < L_k/λ_2 - (a fixed positive multiple of N)` on them. For `v >= u_c` this is [T]. For `v <= u_c` it is, by [S], enough that for some `a` and `b`, which may depend on `d` and `v`,

    C(v)  >  θ(v)        for 0 <= v <= u_c.                                                             (1)

Both sides are continuous in `v`, so then the difference has a positive minimum.

## 2. Many degrees at once

Fix `a` and `B > 0`, and take `b = B/(ad)`, so that `abd = B` for every `d`.

**Lemma 1.** For `d >= 65` the numbers `r`, `κ` and `u_c` fall when `d` grows, and `λ_2` grows.

*Proof.* `μ` falls, so `λ_2` grows and `κ` falls. For `r`: let `Y_d = m/d` be the mean of `d` independent coins with chance `a`. Then `r` is the mean of `φ_b(Y_d)` with `φ_b(y) = (1+b)/(1+b+(B/a)y)`. This function is convex in `y`. If `Y_{d+1}` is known, the conditional mean of `Y_d` is `Y_{d+1}`, because one may leave out each of the `d+1` coins with the same chance. So by Jensen's inequality the mean of `φ_b(Y_d)` for fixed `b` does not grow with `d`. And `φ_b(y)` grows with `b`, while `b = B/(ad)` falls.

*u_c.* Write `D` for `d` times the derivative in `d`. `D λ_2 = μ(d-2)/(2(d-1)) < μ/2` and `D log h_1 > 1/log(d-1)`, so `D log u_c < μ/(2λ_2) - 1/log(d-1)`. This is negative if `μ log(d-1)/λ_2 < 2`. At `d = 65` the left side is `1.36`, and it falls, because `D log μ + D log log(d-1) = -(d-2)/(2(d-1)) + d/((d-1)log(d-1)) < 0` as soon as `log(d-1) > 2d/(d-2)`. ∎

**Lemma 2.** Let `d_0 <= d <= d_1`, where `d_1 = infinity` is allowed. Let `r, κ, u_c` be the numbers for `d_0`, `Λ` the value of `λ_2` for `d_1` (`Λ = 1` for infinity), and

    C_*(v) = (1/2)(1-c-κ)/(1+ΛBc),        c = r + v(1-r),        q = (1-r)/(1-r-κ) + ΛB(1-r)/(1+ΛBr).

If

    C_*(0) > u_c/2,        C_*(0)(1 - q u_c/2) > u_c/8,        C_*(u_c) > u_c/8,

then (1) holds for all these `d`.

*Proof.* By Lemma 1 `C(v) >= C_*(v)` for all these `d`, as long as `C_*(v) >= 0`; and this holds on `[0,u_c]`, because `C_*` falls and `C_*(u_c) > 0`. The function `θ(v)` grows with `u_c` for `v <= u_c`, since the derivative is `(u_c²-v²)/(2u_c²)`. So it is enough to compare `C_*` with `θ` for `d_0`. Both fall in `v` and are convex; `C_*` is a quotient of two linear functions. Its tangent at `v = 0` is `C_*(0)(1-qv)`, and it lies below `C_*`. On `[0,u_c/2]` the convex function `θ` lies below its chord, which goes from `u_c/2` to `θ(u_c/2) = u_c/8`. By the first two inequalities the tangent is above this chord at both ends, so in between as well. On `[u_c/2,u_c]` we have `θ <= u_c/8 < C_*(u_c) <= C_*`. ∎

## 3. Five blocks

| degrees | `a` | `B` | `r` | `u_c` | `C_*(0) > u_c/2` | `C_*(0)(1-qu_c/2) > u_c/8` | `C_*(u_c)` |
|---|---|---|---|---|---|---|---|
| 65 to 66 | 0.225 | 4.8 | 0.22432 | 0.37404 | 0.18771 > 0.18702 | 0.09325 > 0.04676 | 0.06817 |
| 67 to 69 | 0.225 | 4.8 | 0.22280 | 0.37273 | 0.18862 > 0.18637 | 0.09367 > 0.04660 | 0.06869 |
| 70 to 80 | 0.23 | 5 | 0.21435 | 0.37085 | 0.18889 > 0.18543 | 0.09080 > 0.04636 | 0.06764 |
| 81 to 232 | 0.23 | 5 | 0.20799 | 0.36462 | 0.18578 > 0.18231 | 0.08663 > 0.04558 | 0.06626 |
| 233 to infinity | 0.24 | 7.25 | 0.13622 | 0.32195 | 0.20535 > 0.16098 | 0.06621 > 0.04025 | 0.06721 |

`r` and `u_c` belong to the smallest degree of the block. All numbers were calculated with 40 digits; upper bounds are rounded up and lower bounds down. So (1) holds for every `d >= 65`. In a calculation the bound still passes at `d = 64`, by 2 in `10^6`; we do not use that. At `d = 63` we found no choice of the two parameters that is enough.

## 4. End of the proof

*Upper half.* The layers `k >= ρ_0 N` disappear by sections 1 to 3. For the layers `1 <= k <= ρ_0 N` and for the rare event the argument is that of [D], section 6, word for word. So the total variation distance at time `(1+δ) t_rel log N` tends to 0, from every start.

*Lower half.* As in [F], section 6. ∎
