---
rg: 2
id: homogeneous-potentials-reach-spanning-tree-cost-proof
kind: route
title: "Average the value of a finite game over a Poisson sample of blocks: Jensen gives the inequality, the variance pays for the error; then average over scales to make it homogeneous"
target: homogeneous-potentials-reach-spanning-tree-cost
requires:
  - online-spanning-tree-equation-has-one-solution
  - online-spanning-tree-cost-has-a-polynomial-rate
---

Notation as in the claim. `π+e` is a partition after the edge `e` is added, `F_n` is the least expected price of a spanning tree on `n` points, `C_n = F_n(1,...,1)`, and `c = lim C_n`. `p(X)` is the mass of a set `X`, and `∫∫ p p f(a,b)` means `∫∫ p(da) p(db) f(a,b)`. For `λ > 0` let `S_λ p` be the law `p` with all sizes multiplied by `λ`. The constants `C, C_1, ...` never depend on the law `p`.

## 1. No potential exceeds c

This is Shmalo's observation. We include a proof. Let `U` be a potential. For a partition `π` of `n` points into blocks let `Φ(π) = U(p)`, where `p_i` is the fraction of the points in blocks of size `i`. If `e` joins blocks of sizes `i` and `j`, then `π+e` has the law `p - ℓ_ij/n`. So by (P2) `|n(Φ(π) - Φ(π+e)) - G_ij(p)| ≤ C/n`. There are `n^2 p_i p_j` edges `e` between sizes `i ≠ j` and at most `n^2 p_i^2/2` for `i = j`. By (P3) and Minkowski

`(1/2) Σ_e (Φ(π) - Φ(π+e))^2 ≤ (√Φ(π) + C/n)^2 ≤ Φ(π) + (C_1/n)(1 + Φ(π))`.

Let `M` be the maximum of `Φ` over the partitions of `n`, and `0 < ε ≤ 1`. For any strategy consider the price paid until time `t`, plus `Φ(π_t)/(1-t+ε)`. If offers on the edge `e` are accepted at the rate `r`, they cost at least `r^2/2` per time. So the drift is at least `(Φ - (1/2) Σ_e (Φ(π_t) - Φ(π_t+e))^2)/(1-t+ε)^2 ≥ -(C_1/n)(1+M)/(1-t+ε)^2`. At the end there is one block, and `Φ = U(δ_1)/n^2` by (P1). Hence

`F_n(π) ≥ Φ(π)/(1+ε) - C_1(1+M)/(nε) - U(δ_1)/(n^2 ε)`.

Since `F_n ≤ 4`, the case `ε = 1` with `Φ(π) = M` shows that `M` is bounded for `n -> ∞`. Now take single points, let `n -> ∞` and then `ε -> 0`. This gives `c ≥ U(δ_1)`.

## 2. A game with real sizes

Fix `A ≥ 1`, `0 < h ≤ 1 ≤ K` and `n ≥ 1`. There is a finite collection `π` of *ordinary* blocks with sizes in `(0,K]` and a *pool* of mass `θ > 0`. For two ordinary blocks of sizes `a, b` offers come with the intensity `ab dt dw` in time `t ≥ 0` and price `w ≥ 0`, for an ordinary block and the pool with `aθ dt dw`. An offer that is bought joins the two, and sizes add up. A block with a size above `K` joins the pool at once, for free. The buyer may stop at any time `t`, and then pays `t/4` and `(A/n)χ(a)` for each ordinary block `a` that is left, with `χ(a) = min(1, a/h)`. Let `e(π,θ)` be the least expected cost. Let `Y(π) = (A/n) Σ_(a in π) χ(a)`; stopping at once shows `e(π,θ) ≤ Y(π)`.

**Lemma 1.** *Write `Δ` for the drop of `e` when two blocks, or a block and the pool, are joined.*
(a) `(1/2) Σ_(pairs) ab Δ_ab^2 + (1/2) Σ_a aθ Δ_a^2 ≤ 1/4`, *and all drops are* `≥ 0`.
(b) `0 ≤ e(π,θ) - e(π,θ+x) ≤ (x/θ) Y(π)` *for* `x > 0`.
(c) *Let `D_a e = e(π+a,θ) - e(π,θ)`, where `π+a` is `π` with one more ordinary block `a`. Then `|D_a e| ≤ (A/n)χ(a) + (a/θ) Y(π)`.*

*Proof.* (a) The inequality with `[Δ]_+` is proved like Lemma 1(a) in `online-spanning-tree-equation-has-one-solution-proof`: by induction on the number of ordinary blocks `e` is the smaller one of `Y(π)` and of the solution `r` of the equation with `1/4` (if there is one). The drops are `≥ 0`: after a merger copy, with the same offers, the best buyer of the state before it, and skip offers inside a block. The partition stays coarser. So each ordinary block that is left at the end is a union of ordinary blocks of the other buyer, and `χ(a+b) ≤ χ(a) + χ(b)`.
(b) More pool mass can be ignored. Conversely, let the pool have the mass `θ`, and copy the best buyer for `θ+x`. Where that one buys offers of the pool up to the price `w`, buy up to `(1+x/θ_t)w`, where `θ_t ≥ θ` is the present mass. Then mergers happen at the same rates, and prices are higher by a factor of at most `1+x/θ`. So `e(π,θ) ≤ (1+x/θ) e(π,θ+x)`.
(c) The new block can be ignored, so `D_a e ≤ (A/n)χ(a)`. By (b) and (a) `e(π,θ) ≤ e(π,θ+a) + (a/θ)Y(π) ≤ e(π+a,θ) + (a/θ)Y(π)`. QED

**Scaling.** If `n, K, h` and all sizes and masses are multiplied by `σ`, then all intensities are multiplied by `σ^2` and the final payments by `1/σ`. So `e` is multiplied by `1/σ`.

## 3. The average over a Poisson sample

Fix `0 < γ ≤ 1/4` and a smooth probability density `ω` on the line that is 0 outside `[γ,2γ]`. For a finitely supported law `p` on `(0,∞)` let `ν(da) = p(da)/a` on `(0,K]`, and `q = p((K,∞))`. Let `Π` be a Poisson process on `(0,K]` with intensity `nν`, let `g` be independent with density `ω`, and

`θ = n(g + q)`, `W(p) = E e(Π,θ)`.

So `Π` is a sample of the small blocks, the large ones are in the pool, and there is a small additional pool. Let `P_ab(p)` be the derivative of `W` at `p` in the direction `ℓ_ab`, that is, `-d/dt W(p - tℓ_ab)` at `t = 0`.

**Proposition.** `(1/4) ∫∫ p p P_ab(p)^2 ≤ (1/2 + C_2/√n)^2` *for all `p`, where `C_2` depends only on `A, K, h, γ, ω`.*

*Proof.* We have `E Y(Π) = A∫χ dν ≤ A/h`, since `χ(a)/a ≤ 1/h`, and the variance of `Y(Π)` is at most `A^2/(nh)`. So `E Y(Π)^2 ≤ C`. By Lemma 1(b), `e` is Lipschitz in `θ`, with `|e_θ| ≤ Y(Π)/(γn)`.

*The derivative.* The derivative of `W` with respect to the mass of `ν` at `x` is `n E D_x e`. The derivative with respect to `q` is `n E e_θ`. For `a, b ≤ K` let `D_ab e = e(Π+a+b) - e(Π+a) - e(Π+b) + e(Π)`, and `r(x) = e(Π,θ+x) - e(Π,θ) - x e_θ(Π,θ)`. Then

* `P_ab = n E Δ_ab - n E D_ab e` if `a+b ≤ K`, where `Δ_ab` is the drop for joining `a` and `b` in `Π+a+b`;
* `P_ab = n E Δ_ab - n E D_ab e + n E r(a+b)` if `a, b ≤ K < a+b`, with the same meaning of `Δ_ab`;
* `P_ab = n E Δ_a + n E r(a)` if `a ≤ K < b`, where `Δ_a` is the drop for joining `a` and the pool in `Π+a`;
* `P_ab = 0` if `a, b > K`.

*The main part.* By Jensen `(E Δ)^2 ≤ E Δ^2`. By the formula of Mecke, `n^2 ∫∫ p p E Δ_ab^2` over `a, b ≤ K` is the expectation of `Σ ab Δ_ab^2` over the ordered pairs of different blocks in `Π`. Likewise `n∫ p(da) E Δ_a^2 = E Σ_(a in Π) aΔ_a^2`. So the main part of `(1/4)∫∫ p p P_ab^2` is at most

`E [ (1/2) Σ_(pairs in Π) ab Δ_ab^2 + (1/2) nq Σ_(a in Π) a Δ_a^2 ] ≤ 1/4`,

by Lemma 1(a) and `nq ≤ θ`.

*The second differences.* For fixed `θ`, the expansion of the variance by Last and Penrose gives `(1/2) ∫∫ (E D_ab e)^2 n^2 ν(da)ν(db) ≤ Var e(Π,θ)`, and the Poincaré inequality for Poisson processes `Var e(Π,θ) ≤ ∫ E (D_a e)^2 nν(da)`. By Lemma 1(c), with `∫χ^2 dν ≤ 1/h` and `∫a^2 dν ≤ K`, this is at most `C/n`. As `p(da)p(db) = ab ν(da)ν(db) ≤ K^2 ν(da)ν(db)`, we get `(1/4) ∫∫ p p (n E D_ab e)^2 ≤ (K^2/2) sup_θ Var e(Π,θ) ≤ C/n`.

*The term `r`.* `E e_θ(Π,θ+u) - E e_θ(Π,θ)` is the integral of `E e_θ(Π,n(g+q))` against `ω(g-u/n) - ω(g)`. So it is at most `(u/n) ∫|ω'| · E Y(Π)/(γn)`. Hence `|n E r(x)| ≤ C x^2/n ≤ C/n` for `x ≤ 2K`. Now add the three parts with Minkowski. QED

## 4. All scales

For `σ > 0` let `W^σ(p) = σ^(-1) W(S_(1/σ) p)`. By the scaling in section 2 this is the function `W` for the numbers `σn, σK, σh` in place of `n, K, h`. Since `S_(1/σ) ℓ_ab = σ ℓ_(a/σ,b/σ)`, the proposition holds for `W^σ` with the same `C_2`.

**The scale of a law.** Fix `0 < η ≤ 1/2` and let `φ(x) = x^(-1/2) (x^2+η^2)^(-3/4)`. This is decreasing from `∞` to 0, and

`φ(x) ≤ x^(-2)`, `1/2 ≤ -xφ'(x)/φ(x) ≤ 2`, `φ(x) ≥ x^(-2)/2` for `x ≥ η`, `φ(x) ≥ η^(-2)/2` for `x ≤ η`.   (1)

So there is exactly one `s = s(p)` with `∫ φ(a/s) p(da) = 1`. Clearly `s(S_λ p) = λ s(p)`. Along `p_t = p - tℓ_ab` we get `(log s)' = Λ_ab/J` with `J = -∫ (a/s)φ'(a/s) p(da)`, which lies in `[1/2,2]`, and `Λ_ab = aφ(a/s) + bφ(b/s) - (a+b)φ((a+b)/s)`. By (1), `(aφ(a/s))^2 ≤ s^2 φ(a/s)`, and `φ` is decreasing. So `(1/4) ∫∫ p p Λ_ab^2 ≤ (1/4)·3·3 s^2`, and

`(1/4) ∫∫ p p ((log s)')^2 ≤ (3s)^2`.   (2)

**The potential.** Let `κ` be a smooth probability density on the line that is 0 outside `[0,1]`, let `L ≥ 1`, and

`V(p) = ∫_0^L W^(s(p)exp(τ))(p) κ(τ/L) dτ/L`.

By the choice of `s`, `V(S_λ p) = λ^(-1) V(p)`.

**Lemma 2.** *If `2Aη^2 ≤ h` and `γn ≥ 1`, then `W^σ(p) ≤ C_3/s(p)` for all `p` and all `σ ≥ s(p)`, where `C_3` depends only on `γ`.*

*Proof.* By scaling let `s(p) = 1`, so `σ ≥ 1` and `∫φ dp = 1`. By (1), `∫_(a ≥ η) a^(-2) p(da) ≤ 2` and `p((0,η)) ≤ 2η^2`. Write `n' = σn` and `h' = σh`. The buyer ignores blocks below `η`. They cost at the end on average at most `A∫_(a<η) p(da)/h' ≤ 2Aη^2/h ≤ 1`. The other blocks `a_1, ..., a_(k-1)` and the pool `a_k = θ` are joined. Let `m` be the sum of all `a_i` and `Φ = (4/m)(Σ 1/a_i - 1/m)`. This is 0 for one block. If two blocks `a, b` are joined, `Φ` drops by `(4/m)(1/a + 1/b - 1/(a+b))`, and

`(1/a + 1/b - 1/(a+b))^2 = 1/a^2 + 1/b^2 + 1/(a+b)^2`.   (3)

So half of the sum of `ab` times the squared drops is at least `(8/m^2) Σ_(pairs) (b/a + a/b) = (8/m)(Σ 1/a_i - k/m)`. This is at least `Φ`, since `Σ 1/a_i ≥ k^2/m ≥ (2k-1)/m`. As in Lemma 3(a) of `online-spanning-tree-equation-has-one-solution-proof`, if one buys at prices up to the drop of `Φ` divided by the remaining time, all is joined in the time 1 at an expected price of at most `Φ`; in the time `T` it is `Φ/T`. (That large blocks join the pool for free only helps, as in Lemma 1(a).) With `T = 2√Φ` the cost in the game is at most `T/4 + Φ/T = √Φ`. Since `m ≥ θ ≥ γn'`, the mean of `Φ` is at most `(4/γ)(∫_(a ≥ η) a^(-2) p(da) + 1/γ) ≤ (4/γ)(2 + 1/γ)`. QED

From now on let `2Aη^2 ≤ h` and `γn ≥ 1`.

**The inequality for `V`.** The derivative of `V` in the direction `ℓ_ab` is the average of the derivatives of the `W^σ` for fixed `σ`, and a term from `s`. That one is `(log s)'` times `∫ W^(s exp(τ))(p) κ'(τ/L) dτ/L^2`, which is at most `C C_3/(Ls)` by Lemma 2. By the proposition, (2) and Minkowski

`(1/4) ∫∫ p p (P^V_ab)^2 ≤ (1/4)(1+ε_1)^2` with `ε_1 = 2C_2/√n + C_4/L`,   (4)

where `C_4` depends only on `γ` and `κ`. Let `U = V^2/(1+ε_1)^2`. Its derivative is `G_ab = 2V P^V_ab/(1+ε_1)^2`, so (4) gives `(1/4)∫∫ p p G_ab^2 ≤ V^2/(1+ε_1)^2 = U`. This is (P3), and (P1) is clear.

**(P2).** By (P1) let `s(p) = 1`. We show that the first two derivatives of `V` along `p_t = p - tℓ_ab` are bounded at `t = 0` by a number that depends on `A, K, h, γ, ω, n, L, η, κ`, but not on `p, a, b`; and `V ≤ C_3`. Write `V(p) = ∫ W^σ(p) κ((log σ - log s(p))/L) dσ/(σL)`. Then derivatives by `s` fall on `κ`. For fixed `σ` in `[1,e^L]` the function `W^σ` depends on `t` through the masses of `ν` at the points among `a, b, a+b` that are at most `σK`, and through `q`, where `t` appears with a factor of at most `2σK` (if `a, b > σK`, then `q` does not change). A derivative by a mass of `ν` is `σn` times the mean of a first difference of `e`, a second derivative is `(σn)^2` times the mean of a second difference; these are bounded by Lemma 1(c). Derivatives by `q` fall on `ω`. The first two derivatives of `log s` are bounded, since `|xφ(x)|` and `|x·xφ'(x)|` are at most `2/η`, and `|(x d/dx)^2 φ| ≤ Cφ`. This gives (P2).

## 5. The value at single points

Let `ε > 0`. We choose the numbers in this order: `γ` small, `A` large, `K ≥ A^2`, `L` large, `h = e^(-L)/2`, `η` small with `2Aη^2 ≤ h`, and `n` large, in particular `γn > K`. By (1), `1 ≤ s(δ_1) ≤ 2`. So `V(δ_1)` is an average of numbers `W^σ(δ_1)` with `1 ≤ σ ≤ 2e^L`, and `σh ≤ 1`.

*Each `W^σ(δ_1)` is at least `√c - ε`.* Let `n' = σn`, `K' = σK`. Now `Π` consists of `N` single points, where `N` is a Poisson variable with mean `n'`, and `θ` is in `[γn',2γn']`. All blocks have integer sizes, and `χ = 1` for them. With probability close to 1 we have `N ≥ (1-γ)n'`. Then let `θ'` be the least integer `≥ θ` and `m = N + θ'`, so `m ≥ n'`. By Lemma 1(b), `e(Π,θ) ≥ e(Π,θ')`. This is at least the value `e_m` of the game with `m` points and the cut-off `K'` (more exactly, the integer part of `K'`; all sizes are integers, so this is the same game) in section 1 of `online-spanning-tree-cost-has-a-polynomial-rate-proof`, since that one has the final payment `A/m ≤ A/n'` for each block. By Lemma 1 there, `e_m ≥ √F_m(π) - β - 4/(β√m)`, where `π` consists of `N` single points and one block of `θ'` points, and `β ≤ 1/A + A/K`. By Lemma 3(b) of `online-spanning-tree-equation-has-one-solution-proof`, `√F_m(π) ≥ √C_m - 2√((θ'+1)/m)`, and `(θ'+1)/m ≤ 2γ + 2/n'`. All errors are small.

So `V(δ_1) ≥ √c - ε`, and `U(δ_1) ≥ (√c - ε)^2/(1+ε_1)^2` with `ε_1` as small as we like. Together with section 1 the supremum is `c`. QED

## 6. The simplest potentials

Let `B(p) = ∫ a^(-2) p(da)`. For `U = kB` with a number `k`, (3) gives

`(1/4) ∫∫ p p G_ab^2 = k^2 ( B/2 + (1/4) ∫∫ p p (a+b)^(-2) )`.

As `(a+b)^2 ≥ 4ab` and `(∫ a^(-1) dp)^2 ≤ B`, the last integral is at most `B/4`. So (P3) holds for `k = 16/9`, and `c ≥ 16/9`. In the other direction, for `k = 2` the right side is at least `U`. For `n` single points the function `Φ = (2+ε)(1/n)Σ 1/a_i`, with the sum over the blocks, shows in the same way `c ≤ 2`: half the sum of the squared drops is at least `(2+ε)^2 (1/2)(1/n)(Σ 1/a_i - k/n)` for `k` blocks, which is at least `Φ` as long as `k ≥ 1 + 2/ε`, because `Σ 1/a_i ≥ k^2/n`. So in the time `1-δ` one gets down to fewer than `1 + 2/ε` blocks at a price of at most `(2+ε)/(1-δ)`, and these are joined in the time `δ` at a price of order `1/(nεδ)`. So `16/9 ≤ c ≤ 2`.
