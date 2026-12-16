---
rg: 2
id: distances-to-the-boundary-add-up-to-the-size-proof
kind: route
title: "Move a long geodesic by all automorphisms; if every geodesic had heavy ends, all descending geodesics from one vertex would stay together, against the size of an orbit"
target: distances-to-the-boundary-add-up-to-the-size
requires: []
---

Let `G`, `Γ`, `d` be as in the claim. `Γ` is a locally compact group, and the stabilizer `Γ_v` of a vertex is compact and open. Let `|·|` be a left Haar measure on `Γ`, and `w(v) = |Γ_v| > 0`, the *weight* of `v`. A *geodesic* is a sequence of vertices `ℓ(0), ..., ℓ(n)` with `d(ℓ(i), ℓ(j)) = |i - j|` for all `i, j`.

**Weights.**

* (W1) The set of all `γ` with `γy = x` is a left coset of `Γ_y`. So it has the measure `w(y)`.
* (W2) For each `γ` there is a number `δ(γ) > 0` with `w(γv) = δ(γ) w(v)` for all `v`, and `δ(γγ') = δ(γ)δ(γ')`. For `Γ_(γv) = γ Γ_v γ^-1`, and right translation by a fixed element multiplies the measure by a constant. If `γ` fixes a vertex, then `δ(γ) = 1`.
* (W3) `w(x)/w(y) = |Γ_x y| / |Γ_y x|`, where `|Γ_x y|` is the number of points of the orbit, since both groups contain `Γ_x ∩ Γ_y` with these indices. So for neighbours the ratio is at most `κ`, where `κ ≥ 2` is the degree of `G`.

## 1. A geodesic with light ends is enough

Let `ℓ` be a geodesic from `u` to `v`, let `L` be the set of its vertices, and `W = Σ_(y in L) w(y)`. By (W1) the set of all `γ` with `x in γL` has the measure `W`, for each vertex `x`. So

`|A| W = ∫ |A ∩ γL| dγ`, and `Σ_(x in ∂A) c(x) W = ∫ Σ_(x in ∂A ∩ γL) c(x) dγ` for each function `c`.

*Case 1: `γu` and `γv` are not in `A`.* Suppose that `A ∩ γL` is not empty. Follow `γℓ` from `γu` to `γv`. Let `x` be the vertex before the first vertex in `A`, and `y` the vertex after the last one. Both are in `∂A`, and `x ≠ y`. All points of `A ∩ γL` lie strictly between them. So

`|A ∩ γL| ≤ d(x,y) - 1 ≤ d(b,x) + d(b,y) - 1`.

If `b` is not in `∂A`, then `d(b,z) - 1/2 > 0` for all `z` in `∂A`, so the right side is at most `Σ_(z in ∂A ∩ γL) (d(b,z) - 1/2)`. In any case it is at most `Σ_(z in ∂A ∩ γL) d(b,z)`.

*Case 2: `γu` or `γv` is in `A`.* By (W1) the measure of these `γ` is at most `|A| (w(u) + w(v))`. Two points of `A ∩ γL` have a distance of at most the diameter of `A`. So `|A ∩ γL| ≤ diam(A) + 1`.

Now integrate over all `γ`, and use in Case 2 that the sums over `∂A ∩ γL` are not negative. We get

`|A| W ≤ W Σ_(x in ∂A) d(b,x) + |A| (diam(A) + 1)(w(u) + w(v))`,

and for `b` not in `∂A` the same with `d(b,x) - 1/2`. By item 3 we can choose `ℓ` such that `(w(u) + w(v))/W` is as small as we like. This gives items 1 and 2. On the infinite path with `A = {1, ..., n}` and `1 ≤ b ≤ n` the sum in item 2 is `(b - 1/2) + (n + 1 - b - 1/2) = n`. So items 1 and 2 follow from item 3.

If all weights are equal, then item 3 is clear: `G` has geodesics of every length `n`, and `W/(w(u) + w(v)) = (n+1)/2`. **From now on we suppose that the weights are not all equal, and that item 3 is false.** So there is a `K ≥ 1` such that for each geodesic `ℓ` of any length `n`

(D) `Σ_(i=0..n) w(ℓ(i)) ≤ K (w(ℓ(0)) + w(ℓ(n)))`.

We derive a contradiction.

## 2. Every geodesic goes down steeply and then up steeply

Put `C = 2K` and `θ = 1 - 1/(2K)`, so `0 < θ < 1`. Call a geodesic `α` of length `n` *steep* if `w(α(j)) ≤ C θ^(j-i) w(α(i))` for all `0 ≤ i ≤ j ≤ n`. A part of a steep geodesic (in the same direction) is steep.

**Lemma 1.** Let `ℓ` be a geodesic of length `n`, and let `w(ℓ(m))` be the smallest weight on it. Then `ℓ(0), ..., ℓ(m)` is steep, and so is `ℓ(n), ℓ(n-1), ..., ℓ(m)`.

*Proof.* Let `T_i = Σ_(j=i..m) w(ℓ(j))` for `i ≤ m`. By (D) for the part from `i` to `m` we have `T_i ≤ 2K w(ℓ(i))`. So `T_(i+1) = T_i - w(ℓ(i)) ≤ θ T_i` for `i < m`, and `w(ℓ(j)) ≤ T_j ≤ θ^(j-i) T_i ≤ 2K θ^(j-i) w(ℓ(i))`. The second part follows by reversing `ℓ`. QED

*Levels.* Let `α` be a steep geodesic from `x`, and `0 < μ < w(x)`. If `α` has a vertex of weight at most `μ`, we say that `α` *reaches* the level `μ`, and `α[μ]` is the number of steps to the first such vertex. Its weight is in `(μ/κ, μ]`, by (W3). For `μ = w(x)` put `α[μ] = 0`.

**Lemma 2.** Let `a = 1/log κ`, `b₀ = 1/log(1/θ)`, `b₁ = 1 + b₀ log C`. Let `β` be a steep geodesic from a vertex `y` with weight in `(μ₁/κ, μ₁]`, let `μ₂ ≤ μ₁`, and let `u` be the number of steps to its first vertex with weight at most `μ₂`. Put `R = log(μ₁/μ₂)`. Then `aR - 1 ≤ u ≤ b₀R + b₁`.

*Proof.* The first vertex has weight larger than `μ₁/κ`, and the last at most `μ₂`. So `κ^u ≥ μ₁/(κ μ₂)`, which is the lower bound. If `u ≥ 1`, then the vertex after `u - 1` steps has a weight larger than `μ₂` and at most `C θ^(u-1) μ₁`. So `u - 1 ≤ b₀(R + log C)`. QED

## 3. The gain

Let `α`, `α'` be two steep geodesics from the same vertex `x` that both reach the level `μ < w(x)`. Let `i = α[μ]`, `i' = α'[μ]`. The *gain* is

`g(α, α', μ) = i + i' - d(α(i), α'(i'))`.

By the triangle inequality it is not negative, and it does not go down if `μ` goes down. (If `i` and `i'` grow by `p` and `p'`, then the distance grows by at most `p + p'`.)

**(S)** If `w(x) > 2Kμ`, then `g ≥ 1`. For if `g = 0`, then the way from `α(i)` back to `x` and on to `α'(i')` is a geodesic. By (D) we get `w(x) ≤ K(μ + μ)`.

**Lemma 3.** Let `μ₂ < μ₁ ≤ w(x)` with `R = log(μ₁/μ₂) > log κ`, and suppose that `α` and `α'` reach `μ₂`. Let `y = α(α[μ₁])`, `y' = α'(α'[μ₁])` and `E = d(y,y')`. Suppose `E ≥ E(R)`, where `E(R) = 2b₀(R + log C)`. Let `ζ` be a geodesic from `y` to `y'`. Then `ζ` and the reversed `ζ'` start with steep parts that reach `μ₂`, and

`g(α, α', μ₂) ≥ g(α, α', μ₁) + g₁ + g₂`,

where `g₁` is the gain of the rest of `α` after `y` and of the steep first part of `ζ` at the level `μ₂`, and `g₂` the gain of the rest of `α'` after `y'` and of the steep first part of `ζ'` at the level `μ₂`.

*Proof.* The weights of `y` and `y'` are in `(μ₁/κ, μ₁]`, so they are larger than `μ₂`. Let `w(ζ(m))` be the smallest weight on `ζ`. By Lemma 1 both `ζ(0), ..., ζ(m)` and `ζ(E), ..., ζ(m)` are steep. One of them has length at least `E/2`, so `w(ζ(m)) ≤ C θ^(E/2) μ₁ ≤ μ₂`. So both parts reach `μ₂`, after `t ≤ m` and `t' ≤ E - m` steps, and `t + t' ≤ E`. Let `u` and `u'` be the numbers of steps from `y` and `y'` to the level `μ₂` on `α` and `α'`, and let `z`, `z'` be the vertices reached there. Then

`d(z,z') ≤ d(z, ζ(t)) + (E - t - t') + d(ζ'(t'), z') = (u + t - g₁) + (E - t - t') + (u' + t' - g₂) = E + u + u' - g₁ - g₂`.

So `g(α, α', μ₂) = α[μ₁] + u + α'[μ₁] + u' - d(z,z') ≥ α[μ₁] + α'[μ₁] - E + g₁ + g₂`. QED

For `0 < β ≤ 1` let `H(β)` be the statement: *there is a number `B` such that `g(α, α', μ) ≥ β(α[μ] + α'[μ]) - B` for all steep geodesics `α`, `α'` from a common vertex and all levels `μ` that both reach.*

**Lemma 4.** Let `R > log κ` and `0 < β ≤ 1`. Suppose that `g₁ + g₂ ≥ β(u + u')` in each situation of Lemma 3 with this `R`. Then `H(β)` holds.

*Proof.* Let `α`, `α'`, `x`, `μ` be given. Put `μ_k = w(x) e^(-kR)`, and let `N` be the largest `k` with `μ_k ≥ μ`. Let `s_k = α[μ_k] + α'[μ_k]`, let `E_k` be the distance between the two vertices reached at the level `μ_k`, and `g_k = s_k - E_k`. So `s_0 = E_0 = g_0 = 0`. By Lemma 2, `s_(k+1) - s_k ≤ M`, where `M = 2(b₀R + b₁)`, and `α[μ] + α'[μ] - s_N ≤ M`. Let `k ≤ N` be the last index with `E_k < E(R)`; it exists if `E(R) > 0`, which is so. Then `g_k ≥ s_k - E(R) ≥ β s_k - E(R)`. If `k < N`, then `g_(k+1) ≥ g_k ≥ β s_(k+1) - E(R) - M`, and by Lemma 3 `g_(j+1) - g_j ≥ β(s_(j+1) - s_j)` for `k < j < N`. So in all cases `g_N ≥ β s_N - E(R) - M`, and `g(α, α', μ) ≥ g_N ≥ β(α[μ] + α'[μ]) - E(R) - 2M`. QED

**Lemma 5.** `H(1)` holds.

*Proof.* *Start.* Choose `R > log(2Kκ)`. In the situation of Lemma 3 we have `w(y) > μ₁/κ > 2Kμ₂`, and the same for `y'`. By (S) `g₁ ≥ 1` and `g₂ ≥ 1`. By Lemma 2 `u + u' ≤ 2(b₀R + b₁)`. So the condition of Lemma 4 holds with `β = 1/(b₀R + b₁)`, which is at most 1. So `H(β)` holds for some `β > 0`.

*Step.* Suppose `H(β)` with the number `B`. In the situation of Lemma 3, with a large `R`, we apply `H(β)` to `g₁` and `g₂`:

`g₁ + g₂ ≥ β(u + t) + β(u' + t') - 2B`.

By Lemma 2 `t + t' ≥ 2(aR - 1)` and `u + u' ≤ 2(b₀R + b₁)`. Let `q = a/(2b₀) > 0`. Then `β(t + t') - 2B ≥ 2β(aR - 1) - 2B` and `qβ(u + u') ≤ β(aR + 2q b₁)`. So for large `R` the first is larger than the second, and `g₁ + g₂ ≥ (1 + q)β(u + u')`. By Lemma 4 we get `H(min(1, (1+q)β))`. The number `q` does not depend on `β`. So after finitely many steps we have `H(1)`. QED

`H(1)` means: there is a number `B` such that `d(α(α[μ]), α'(α'[μ])) ≤ B` for all steep geodesics `α`, `α'` from a common vertex and all levels `μ` that both reach.

## 4. The contradiction

Let `V` be the number of vertices in a ball of radius `B`. The weights are not all equal, so by transitivity there is a `γ` with `δ(γ) < 1`. Fix a vertex `x`, and let `0 < μ < w(x)/V`. By (W2) `w(γ^n x) = δ(γ)^n w(x)`, so there is a vertex `v` with `w(v) ≤ μ`. Take a geodesic from `x` to `v`, and let `α` be its part from `x` to its lightest vertex. By Lemma 1 `α` is steep, and it reaches the level `μ`. Let `p = α(α[μ])`, so `w(p) ≤ μ`.

Let `σ` be in `Γ_x`. By (W2) `σ` keeps all weights. So `σα` is a steep geodesic from `x`, and it reaches the level `μ` at `σp`. By `H(1)` we have `d(p, σp) ≤ B`. So the orbit `Γ_x p` has at most `V` points. But by (W3)

`|Γ_x p| ≥ |Γ_x p| / |Γ_p x| = w(x)/w(p) ≥ w(x)/μ > V`.

This is a contradiction. So item 3 is true, and with Section 1 also items 1 and 2. QED

## 5. A remark: a linear bound in each fixed graph

This is not used above. It is due to the reader of this page. Suppose that the weights are not all equal. Then there are neighbours `x`, `y` with `m = |Γ_x y| > n = |Γ_y x|`. Draw an arrow from `γx` to `γy` for each `γ` in `Γ`. Then `m` arrows leave each vertex and `n` arrows arrive. Arrows go to neighbours of smaller weight, so no edge has arrows in both directions, and `m + n ≤ κ`. Now `m|A|` arrows start in `A`, and at most `n|A|` of them end in `A`. The others end in `∂A`, at most `n` at each vertex. So

`|∂A| ≥ ((m-n)/n) |A| ≥ |A|/n ≥ 2|A|/(κ-1)`,

since `m ≥ n + 1` gives `2n + 1 ≤ κ`. QED

So in a fixed graph item 1 is in question only for sets of bounded size. If `∂A` has at least twice as many points as a ball of radius `κ-1`, then at least half of them are at distance `κ` or more from `b`, so the sum is at least `κ|∂A|/2 ≥ |A|`. If not, then `|A| ≤ (κ-1)|∂A|/2` is bounded.
