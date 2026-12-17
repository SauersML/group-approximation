---
rg: 2
id: every-lipschitz-domain-has-look-ahead-shy-couplings-proof
kind: route
title: "Match the paths by a quantitative form of Hall's theorem: it is enough that the inverse of the probability of getting away from a given path has a finite second moment"
target: every-lipschitz-domain-has-look-ahead-shy-couplings
requires: []
---

Notation as in the claim: `D` is a bounded connected Lipschitz domain in `R^d`, `d ≥ 2`, `cl D` its closure, `|A|` the volume of `A`. Reflected Brownian motion is the diffusion on `cl D` with Dirichlet form `(1/2)∫|∇u|^2` on `H^1(D)`; `P_x` is its law from `x`, and `p_s(x,y)` its transition density. `C, c > 0` are constants that depend only on `D` and may change from line to line.

## 0. Standard facts

(0.1) `c s^(-d/2) exp(-C|x-y|^2/s) ≤ p_s(x,y) ≤ C s^(-d/2) exp(-c|x-y|^2/s)` for `x, y` in `cl D`, `0 < s ≤ 2`. (E. Davies, *Heat Kernels and Spectral Theory*, 1989, for the upper bound; P. Gyrya and L. Saloff-Coste, *Neumann and Dirichlet heat kernels in inner uniform domains*, Astérisque 336 (2011), for both. In `D` the inner distance is at most `C|x-y|`.) The density is continuous, and `x -> P_x` is weakly continuous.

(0.2) `P_x(|X_u - x| ≥ ε for some u ≤ s) ≤ C exp(-c_1 ε^2/s)` for all `ε > 0`, `0 < s ≤ 1`. This follows from the upper bound in (0.1) and the strong Markov property at the first time with `|X_u - x| ≥ ε`: then either `|X_s - x| ≥ ε/2`, or the path moves by at least `ε/2` in the remaining time.

(0.3) There is `Λ ≥ 2`, depending only on `D`, such that for `z` in `cl D`, `0 < ε ≤ 1`, `0 < s ≤ ε^2` and `z_1, z_2` in `cl D` within distance `ε` of `z`, the density at `z_2` of paths from `z_1` at time `s` that have stayed within distance `Λε` of `z` is at least `c s^(-d/2) exp(-C|z_1 - z_2|^2/s)`. *Proof.* By the strong Markov property at the exit time, the density of the other paths is at most the supremum over `0 < u ≤ s` of `C u^(-d/2) exp(-c(Λ-1)^2 ε^2/u)`. For large `Λ` this is largest at `u = s`. Compare with (0.1), where `|z_1 - z_2|^2 ≤ 4ε^2`: since `ε^2/s ≥ 1`, for large `Λ` it is at most half of the lower bound.

(0.4) `|B(x,s) ∩ D| ≥ c s^d` for `x` in `cl D`, `0 < s ≤ 1`, and `Per_D(A) ≥ c min(|A|, |D \ A|)^((d-1)/d)` (relative isoperimetric inequality, V. Maz'ya).

## 1. When is there a perfect matching?

Let `S, T` be Polish spaces with probability measures `μ, ν`, and `E` a closed subset of `S × T`. Put `E(x) = {y : (x,y) in E}`, `E^(-1)(y) = {x : (x,y) in E}`, `p(x) = ν(E(x))`, `p'(y) = μ(E^(-1)(y))`.

**Lemma 1.** If `∫_{p ≤ 1/2} (1/p) dμ ≤ 1` and `∫_{p' ≤ 1/2} (1/p') dν ≤ 1`, then there is a probability measure on `E` with marginals `μ` and `ν`.

*Proof.* By Strassen's theorem (Annals of Mathematical Statistics 36 (1965), 423-439) it is enough that `μ(A) + ν(B) ≤ 1` for all measurable `A, B` with `(A × B) ∩ E` empty. (Use it with `B` open and `A` the complement of the set of all `x` with `E(x) ∩ B` not empty; this set is universally measurable.) Let `A, B` be nonempty and put `q = sup_A p`, `q' = sup_B p'`. For each `x` in `A` the set `B` misses `E(x)`, so `ν(B) ≤ 1 - q`; in the same way `μ(A) ≤ 1 - q'`.

If `q ≤ 1/2`, then `μ(A) ≤ μ(p ≤ q) ≤ q ∫_{p ≤ 1/2} (1/p) dμ ≤ q`, so the sum is at most 1. If `q' ≤ 1/2`, argue in the same way with `p'`. If both are larger than `1/2`, the sum is less than 1. QED

In words: a path that is hard to escape from must be rarer than its own chance to be escaped.

We use this with `S = T = C([0,1], cl D)`, `μ = P_x`, `ν = P_y`, and

`E_ε = {(ξ,η) : |ξ_t - η_t| ≥ ε for all t in [0,1], and |ξ_1 - η_1| ≥ r}`.

This is closed. Write `p_ε(ξ) = P_y((ξ,Y) in E_ε)`. It increases when `ε` decreases.

**Choice of `r`.** By (0.1), `P_y(|Y_1 - z| < r) ≤ C r^d` for all `y, z`. Fix `r` in `(0,1)`, depending only on `D`, such that this is at most `1/4`, and such that a ball of radius `2r` has volume at most `|D|/2` and there are points of `cl D` at distance at least `r`.

## 2. Independent copies rarely come close

**Lemma 2.** Let `X, Y` be independent, started from `x, y` with `|x - y| ≥ r`. Then `P(|X_t - Y_t| ≤ ε for some t ≤ 1) ≤ h(ε)`, where `h` depends only on `D` and `r`, and `h(ε) -> 0` as `ε -> 0`.

*Proof.* By (0.1) the mean time up to 2 with `|X_t - Y_t| ≤ ε` is at most `∫_0^2 C ε^d t^(-d/2) exp(-c r^2/t) dt ≤ C_r ε^d`. If the pair comes within `ε` at a time `t ≤ 1`, then from there on, by the lower bound in (0.1), the mean time within `ε` during the next unit of time is at least `∫_(ε^2)^1 c ε^d u^(-d/2) du`. This is at least `c ε^2` for `d ≥ 3` and `c ε^2 log(1/ε)` for `d = 2` (`ε` small). By the strong Markov property the probability is at most `C_r ε^(d-2)`, or `C_r / log(1/ε)` for `d = 2`. QED

Here `d ≥ 2` is needed, and once more in the step "Growth" of the next section.

## 3. Getting away from a given path

**Lemma 3.** There are `ε_0 > 0` and `K_0 < ∞`, depending only on `D` and `r`, such that `E_x[p_(ε_0)(X)^(-2)] ≤ K_0` for all `x, y` in `cl D` with `|x - y| ≥ r`.

*Idea.* If `X` hurries to corner `Y`, this is expensive for `X`, and `Y`, who may know the path of `X` in advance, can get away at a small part of this expense.

*Proof.* The constants are chosen in the order `κ, V, ε`. For the moment let `0 < κ ≤ 1/4`, `V ≥ 1`, and let `ε` be small, depending on both.

**Steps.** Given a path `ξ` from `x`, let `t_0 = 0`, and let `t_(m+1)` be the first time after `t_m` with `|ξ_t - ξ_(t_m)| ≥ ε`, but at most `t_m + ε^2`. Put `x_m = ξ_(t_m)`, `τ_m = t_(m+1) - t_m ≤ ε^2`, and let `N` be the last `m` with `t_m < 1`. (For this let `ξ` run on after time 1; only the part up to time 1 matters below.) Put `b_m = κε + Vτ_m`.

**Claim.** If `ε` is small enough, depending on `D, r, κ, V`, and `V ≥ V_0(D, r, κ)`, then for every path `ξ` there are points `h_0 = y, h_1, ..., h_N` in `cl D` with

(3.1) `|h_(m+1) - h_m| ≤ b_m`, `|h_m - x_m| ≥ (Λ+2)ε` for all `m ≤ N`, and `|h_N - x_N| ≥ 2r`.

*Proof of the claim.* Let `R_0 = {y}`, and let `R_(m+1)` be the set of all points of `D` at distance less than `b_m` from `R_m` and at distance at least `(Λ+2)ε` from `x_(m+1)`. Each point of `R_N` is the end of a chain with the first two properties. So it is enough to show `|R_N| ≥ (3/4)|D|`, since the ball of radius `2r` around `x_N` has volume at most `|D|/2`.

*A set and its neighbourhood.* For a nonempty set `R` let `f(s)` be the volume of the points of `D` at distance less than `s` from `R`. By the coarea formula and (0.4), `f` is absolutely continuous on `s > 0`, and `f'(s) ≥ c min(f(s), |D| - f(s))^((d-1)/d)` for almost every `s > 0`.

*Beginning.* Let `m_1` be the integer part of `r/(2ε)`. The first `m_1` steps take time at most `m_1 ε^2 ≤ rε/2`. As `t_N ≥ 1 - ε^2`, we have `N ≥ m_1`, and `t_N - t_(m_1) ≥ 1/2`. For `m ≤ m_1` we have `|x_m - y| ≥ r - mε ≥ r/2`, while the points of `R_m` are within `m_1 κε + Vrε/2 ≤ r/8 + Vrε/2 ≤ r/4` of `y`. So their distance from `x_m` is at least `r/4 ≥ (Λ+2)ε`, and in these steps nothing is removed. Hence, as long as the volume is at most `|D|/2`, `|R_m|^(1/d)` grows by at least `c b_m ≥ cκε` in each step. Since `m_1 ε ≥ r/4`, we get `|R_(m_1)| ≥ v_1`, where `v_1 > 0` depends only on `D, r, κ`; we take `v_1 ≤ |D|/2`.

*Growth.* Now let `m ≥ m_1`. For the neighbourhoods of `R_m` we have `f'(s) ≥ g` as long as `v_1 ≤ f(s) ≤ (7/8)|D|`, where `g > 0` depends only on `D, r, κ`. In step `m` we lose at most the volume of a ball of radius `(Λ+2)ε`, which is `C ε^d`. Since `d ≥ 2`, for small `ε` this is at most `gκε/2 ≤ g b_m/2`, and at most `|D|/8`. Hence, by induction for `m ≥ m_1`,

`|R_m| ≥ min(v_1 + (g/2)(b_(m_1) + ... + b_(m-1)), (3/4)|D|)`.

The sum of the `b_i` for `m_1 ≤ i < N` is at least `V(t_N - t_(m_1)) ≥ V/2`. For `V ≥ V_0 = 4|D|/g` this gives `|R_N| ≥ (3/4)|D|`. This proves the claim.

**The price.** Let `h_0, ..., h_N` be as in the claim. Consider the event that for all `m < N` the path `Y` stays within `Λε` of `h_m` during `[t_m, t_(m+1)]` and is within `κε` of `h_(m+1)` at time `t_(m+1)`, and that it stays within `Λε` of `h_N` during `[t_N, 1]`. On this event `(ξ,Y)` is in `E_ε`: during a step `ξ` is within `ε` of `x_m`, so `|ξ_t - Y_t| ≥ (Λ+2)ε - ε - Λε = ε`; and `|ξ_1 - Y_1| ≥ 2r - (Λ+1)ε ≥ r` for small `ε`.

We bound its probability with (0.3), `z = h_m`. For small `ε` we have `b_m + κε ≤ ε`, so the balls of radius `κε` around `h_m` and `h_(m+1)` are within `ε` of `h_m`. Points in the first and in the second one have distance at most `3κε + Vτ_m`. As `τ_m ≤ ε^2`, step `m < N` succeeds, given the past, with probability at least

`c τ_m^(-d/2) (κε)^d exp(-C(3κε + Vτ_m)^2/τ_m) ≥ c κ^d exp(-18Cκ^2 ε^2/τ_m - 2CV^2 τ_m)`.

The last, incomplete step succeeds with probability at least `c`. The `τ_m` with `m < N` add up to at most 1. So with a constant `K ≥ 1` that depends on `D, κ, V`, and `C_2 = 36C`, which depends only on `D`,

(3.2) `p_ε(ξ)^(-2) ≤ K^(N+1) exp(C_2 κ^2 Σ_(m<N) ε^2/τ_m)`.

**The mean.** Now let `ξ = X` be random. By (0.2) and the strong Markov property `P(τ_m ≤ s | past) ≤ C exp(-c_1 ε^2/s)` for `s < ε^2`. Fix `κ ≤ 1/4` with `2C_2κ^2 ≤ c_1/2`; it depends only on `D`. Then `E[exp(2C_2κ^2 ε^2/τ_m) | past] ≤ K_1`, where `K_1` depends only on `D`. Now fix `V = V_0(D, r, κ)`, and then `ε = ε_0`. By Cauchy and Schwarz

`E[p_ε(X)^(-2)] ≤ Σ_j K^(j+1) P(t_j < 1)^(1/2) K_1^(j/2)`.

For `λ > 0` we have `P(t_j < 1) ≤ e^λ E[exp(-λ t_j)] ≤ e^λ q(λ)^j`, where `q(λ)` is the supremum of `E_x[exp(-λτ_0)]` over `x` in `cl D`. By (0.2), `q(λ) -> 0` as `λ -> ∞`, with `ε` fixed. Choose `λ` with `K^2 K_1 q(λ) ≤ 1/4`. Then the series converges, and its sum depends only on `D` and `r`. QED

## 4. End of the proof

Let `|x - y| ≥ r` and `ε ≤ ε_0`. If `p_ε(ξ) ≤ 1/2`, then by the choice of `r` the path `Y` comes within `ε` of `ξ` with probability at least `1/4`. So `P_x(p_ε(X) ≤ 1/2) ≤ 4h(ε)` by Lemma 2. With `p_ε ≥ p_(ε_0)`, Cauchy and Schwarz and Lemma 3,

`E_x[1/p_ε(X) ; p_ε(X) ≤ 1/2] ≤ (K_0 · 4h(ε))^(1/2)`.

Fix `ε ≤ ε_0` such that the right side is at most 1. It depends only on `D`. The same holds with the roles of `x` and `y` exchanged, as `E_ε` is symmetric. By Lemma 1 there is a coupling `π_(x,y)` of `P_x` and `P_y` that is carried by `E_ε`.

**Gluing.** `E_ε` is closed and `x -> P_x` is weakly continuous, so the set of all `(x,y,π)` with `|x - y| ≥ r` and `π` a coupling of `P_x` and `P_y` carried by `E_ε` is closed, and for given `(x,y)` it is compact and not empty. By the selection theorem of Kuratowski and Ryll-Nardzewski `π_(x,y)` can be chosen measurably. Start at `x, y` with `|x - y| ≥ r`, draw the two paths on `[0,1]` from `π_(x,y)`, then those on `[1,2]` from `π` at the positions at time 1, and so on. This never stops, since at integer times the distance is at least `r`. Given the past of both paths up to time `n`, the path of `X` on `[n,n+1]` has law `P_(X_n)`. So `X` is a reflected Brownian motion, and so is `Y`. And `|X_t - Y_t| ≥ ε` for all `t`. QED
