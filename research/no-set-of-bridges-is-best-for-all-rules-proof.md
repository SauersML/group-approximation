---
rg: 2
id: no-set-of-bridges-is-best-for-all-rules-proof
kind: route
title: Two round trips from one place generate a free group that fixes the place; for the estimate cut each way back at the first bridge of its round trip and sum over all ways to it with Cauchy and Schwarz
target: no-set-of-bridges-is-best-for-all-rules
requires: []
---

We use the notation of the statement. All products in `L` are read from left to right, like the way of the walker: `v · (gh) = (v · g) · h`. So the operators of rules multiply like the rules: `(a(bf)) = (ab)f`, on `Γ` and on `L`. The operator of `a* = Σ_g conj(a(g)) g⁻¹` is the adjoint operator, on `ℓ²(Γ)` and on `ℓ²(L)`, since each recipe acts by a permutation. Hence `‖a*a‖_B = ‖a‖_B²` and `‖a*a‖_L = ‖a‖_L²`.

Each `w ∈ L` has a unique *reduced form*: a product in which elements of `Γ ∖ {1}` and letters `β` take turns. Consider the Cayley graph of `L` with respect to `S ∪ {β}`, with edges between `w` and `ws`. It consists of the copies `wΓ` of the Cayley graph of `Γ` and of the edges `{w, wβ}`, which we also call bridges. If a bridge is taken away, the graph has two components. Left multiplication by an element of `L` is an automorphism of this graph, and it commutes with the operators of rules on `ℓ²(L)`.

## 1. Two round trips

Let `B` be a perfect matching, `x ∈ Γ`, and let `{x_1, y_1}`, `{x_2, y_2}` be two different bridges. Put `h_i = (x⁻¹x_i) β (y_i⁻¹x)`. Then `x · h_i = x`: go to `x_i`, over the bridge to `y_i`, and back to `x`. The function `δ_x ∈ ℓ²(Γ)` satisfies `(h_iδ_x)(v) = δ_x(v · h_i) = δ_x(v)`, since `v · h_i = x` exactly if `v = x`. The same holds for `h_i⁻¹`. So `aδ_x = δ_x`, and `‖a‖_B ≥ 1`. Clearly `‖a‖_B ≤ 1`.

*The elements `h_1`, `h_2` generate a free group with basis `h_1, h_2`.* We have `h_i⁻¹ = (x⁻¹y_i) β (x_i⁻¹x)`. In a product of letters `h_i^{±1}` in which no letter is followed by its inverse, the element of `Γ` between two neighboring letters `β` is `p⁻¹q`, where `p` is the end of a bridge at which the first letter leaves it, and `q` is the end at which the second letter enters the next one. For `h_i h_i` this is `y_i⁻¹x_i`, for `h_i⁻¹h_i⁻¹` it is `x_i⁻¹y_i`, and for letters with different indices `p` and `q` are ends of different bridges. In all cases `p ≠ q`. So the product has a reduced form with as many letters `β` as there are letters `h_i^{±1}`, and it is not `1`.

So `ℓ²(L)` is, as a representation of the free group `⟨h_1, h_2⟩`, a multiple of its regular representation, and `‖a‖_L = √3/2` by Kesten's theorem. This proves part 1. ∎

## 2. Recipes that lead back

Let `x ∈ Γ` and let `h ∈ L`, `h ≠ 1`, be a recipe with `x · h = x`. A round trip `(b_1, …, b_t)` with `a_i = b_i′` has the recipe

`q = β γ_1 β γ_2 ⋯ β γ_t`,  `γ_i = a_i⁻¹b_{i+1} ∈ Γ ∖ {1}`,

which leads from `b_1` back to `b_1`. This is a reduced form, and `|q| = Σ_i (1 + d(a_i, b_{i+1}))` is the length of the round trip.

**Lemma 1.** *There are a round trip with recipe `q` and an element `u ∈ L` such that `h = u q u⁻¹`, `|q| ≤ |h|`, and such that the reduced form of `h` begins with the reduced form of `u`, followed by `β`. For given `x` and a given round trip different `h` have different `u`.*

*Proof.* Let `w_1, …, w_m` be the places from which the walker crosses bridges, when they follow the reduced form of `h` from `x`. Then `m ≥ 1`, since `Γ` acts freely on itself. We have

`h = (x⁻¹w_1) β (w_1′⁻¹w_2) β ⋯ β (w_m′⁻¹x)`,

and `w_{i+1} ≠ w_i′` for `1 ≤ i < m`, since the form is reduced. Let `j ≥ 0` be the largest number such that `w_{m+1−i} = w_i′` for `i = 1, …, j`. Then `2j < m`: otherwise take `i = m/2` if `m` is even, which gives `w_{i+1} = w_i′`; if `m` is odd, take `i = (m+1)/2`, which gives `w_i = w_i′`. Both are impossible. The sequence `(b_1, …, b_t) = (w_{j+1}, …, w_{m−j})` is a round trip; the last condition `w_{j+1} ≠ w_{m−j}′` holds, since `j` is maximal. Let `y = w_j′` if `j ≥ 1`, and `y = x` if `j = 0`. Let `T = (x⁻¹w_1) β ⋯ (w_{j−1}′⁻¹w_j) β` be the way from `x` to `y` (`T = 1` if `j = 0`). After the round trip the walker goes from `w_{m−j}′ = a_t` to `y`, since `w_{m−j+1} = w_j′ = y` (or, for `j = 0`, since the recipe ends in `x = y`), and then back over the same bridges. So

`h = T (y⁻¹b_1) β γ_1 β ⋯ γ_{t−1} β (a_t⁻¹y) T⁻¹`.

Put `u = T (y⁻¹b_1)`. Since `γ_t = a_t⁻¹b_1`, we get `u q u⁻¹ = h`. Moreover `u = (x⁻¹w_1) β ⋯ β (w_j′⁻¹w_{j+1})` is the beginning of the form of `h` above, up to the letter `β` for the crossing from `w_{j+1}`. For the lengths, `|h| ≥ d(y, b_1) + (|q| − d(a_t, b_1)) + d(a_t, y) ≥ |q|`. The last claim is clear, since `h = uqu⁻¹`. ∎

**Lemma 2.** *Let `α ∈ ℂ[L]`, where all recipes in `α` have length at most `R`. Let `V` be the number of elements of `L` of length at most `R`. Let `q` be the recipe of a round trip, and let `U` be a set of elements `u ∈ L` such that the reduced form of `u q u⁻¹` begins with the reduced form of `u`, followed by `β`. Then for all `n ≥ 1`*

`Σ_{u ∈ U} |αⁿ(u q u⁻¹)| ≤ n V² ‖α‖_L^n`.

*Proof.* Let `u ∈ U` and `h = uqu⁻¹`. Take away the bridge `{u, uβ}` from the Cayley graph of `L`, and let `A_u` be the component that contains `u`. The way from `1` to `h` along the reduced form of `h` goes first to `u`, then over this bridge, and it uses no bridge twice. So `1 ∈ A_u` and `h ∉ A_u`.

The left translation by `u⁻¹` maps `A_u` to the component `A` of `1` after the bridge `{1, β}` has been taken away.

Now `αⁿ(h)` is the sum of `α(g_1) ⋯ α(g_n)` over all `g_1, …, g_n` with `g_1 ⋯ g_n = h`. Put `w_i = g_1 ⋯ g_i`, so `w_0 = 1 ∈ A_u` and `w_n = h ∉ A_u`. Let `i` be the first index with `w_i ∉ A_u`. The vertices `w_{i−1}` and `w_i` have distance at most `R`, and a shortest path between them uses the bridge `{u, uβ}`. So `w_{i−1} = uk` and `w_i = uk′` with `|k|, |k′| ≤ R`, `k ∈ A`, `k′ ∉ A`. Let `P_u` and `P` be the projections of `ℓ²(L)` to the functions with support in `A_u` and in `A`. The sum of `α(g_1) ⋯ α(g_{i−1})` over all ways from `1` to `uk` in `i − 1` steps that stay in `A_u` is

`((P_u α P_u)^{i−1} δ_{uk})(1) = ((P α P)^{i−1} δ_k)(u⁻¹)`,

where `α` stands for its operator on `ℓ²(L)`; the equality holds since left translations commute with this operator. (For `i = 1` the operator is `P_u` or `P`.) The sum of `α(g_{i+1}) ⋯ α(g_n)` over the rest is `α^{n−i}(k′⁻¹u⁻¹h) = α^{n−i}(k′⁻¹ q u⁻¹)`. Therefore

`αⁿ(uqu⁻¹) = Σ_{i=1}^n Σ_{k ∈ A, k′ ∉ A, |k|,|k′| ≤ R} ((PαP)^{i−1} δ_k)(u⁻¹) · α(k⁻¹k′) · α^{n−i}(k′⁻¹ q u⁻¹)`.

Fix `i, k, k′` and sum over `u`. The sum of `|((PαP)^{i−1}δ_k)(u⁻¹)|²` over all `u ∈ L` is at most `‖α‖_L^{2(i−1)}`. For `c ∈ ℂ[L]` the function `cδ_1` has the values `(cδ_1)(w) = c(w⁻¹)`, so `Σ_g |c(g)|² ≤ ‖c‖_L²`. Hence the sum of `|α^{n−i}(k′⁻¹qu⁻¹)|²` over all `u` is at most `‖α‖_L^{2(n−i)}`, and `|α(k⁻¹k′)| ≤ ‖α‖_L`. By the inequality of Cauchy and Schwarz the sum over `u` of the absolute values is at most `‖α‖_L^{i−1} · ‖α‖_L · ‖α‖_L^{n−i} = ‖α‖_L^n`. There are at most `nV²` triples `(i, k, k′)`. ∎

## 3. Proof of part 2

There are round trips, for example with one crossing, so `r(B) ≥ 0`. If `r(B) = ∞`, there is nothing to show. Let `a` be as in part 2 and `α = a*a`. For `a = 0` or `R = 0` the claim is trivial, so let `a ≠ 0` and `R ≥ 1`. All recipes in `α` have length at most `2R`. The operator of `α` on `ℓ²(Γ)` is positive. Let `x ∈ Γ`. Since `(hδ_x)(x) = δ_x(x · h)`, we have

`⟨αⁿδ_x, δ_x⟩ = Σ_{h: x·h = x} αⁿ(h)`.

If `αⁿ(h) ≠ 0`, then `|h| ≤ 2Rn`. By Lemma 1 each such `h ≠ 1` is of the form `uqu⁻¹`, where `q` belongs to a round trip of length at most `2Rn`. By Lemma 2, for each of these round trips the sum of `|αⁿ(h)|` over all `h` that belong to it is at most `nV²‖α‖_L^n`, where `V` is the number of elements of length at most `2R`. And `|αⁿ(1)| ≤ ‖α‖_L^n`. So

`⟨αⁿδ_x, δ_x⟩ ≤ ‖α‖_L^n (1 + n V² N_B(2Rn))`.

Let `M = e^{2R r(B)}‖α‖_L`. The `n`-th root of the right side has a limes superior of at most `M`. The left side is the `n`-th moment of the spectral measure of `α` at `δ_x`. So this measure is concentrated on `[0, M]`, for every `x`. Hence the spectral projection of `α` for `(M, ∞)` vanishes at all `δ_x`, so it is `0`, and `‖α‖_B ≤ M`. This says `‖a‖_B² ≤ e^{2R r(B)}‖a‖_L²`. ∎

## 4. Bridges with few round trips

Let `η > 0`, and let `D_k` be numbers with `D_k ≥ (5k + 2)/η`. Number the elements of `Γ`. In step `k = 1, 2, …` let `x_k` be the first element that is not yet an end of a bridge, and let `y_k` be an element that has distance at least `D_k` from all of `x_1, …, x_k, y_1, …, y_{k−1}`. It exists, since `Γ` is infinite and balls are finite. Build the bridge `{x_k, y_k}`. In the end each element has exactly one bridge. From now on we only use the distances from `y_k`, so we also cover the example in part 3.

Let `(b_1, …, b_t)` be a round trip, `a_i = b_i′`. The `i`-th *crossing* goes from `b_i` to `a_i` over the bridge with number `k_i`. It is *up* if `b_i = x_{k_i}`, and *down* if `b_i = y_{k_i}`. The `i`-th *move* goes from `a_i` to `b_{i+1} ≠ a_i`; indices are cyclic. Let `κ = max(k_i, k_{i+1})`. The move is *costly* with price number `κ` if `y_κ ∈ {a_i, b_{i+1}}`. The other point is then `x_κ` or an end of a bridge with a smaller number, so `d(a_i, b_{i+1}) ≥ D_κ`. If `k_i = k_{i+1}`, then `{a_i, b_{i+1}} = {x_κ, y_κ}`, and the move is costly. The other moves are *free*. A free move with `k_i < k_{i+1}` has `b_{i+1} = x_{k_{i+1}}`, so the next crossing is up. A free move with `k_i > k_{i+1}` has `a_i = x_{k_i}`, so the crossing before it is down. Therefore a free move with increasing numbers is never followed directly by a free move with decreasing numbers. *Every round trip has a costly move:* otherwise the numbers `k_i` would always increase or always decrease around the cycle.

*Lengths.* So every round trip has length at least `1 + 7/η > 1/η`.

*Counting.* Consider the crossings between two consecutive costly moves with price numbers `p` and `q` (possibly the same move). The number of the first of these crossings is at most `p`, that of the last at most `q`. In between all moves are free, so the numbers first decrease strictly and then increase strictly. The numbers up to the smallest one form a nonempty subset of `{1, …, p}`, the numbers after it a subset of `{1, …, q}`, and these two sets determine all numbers. Before the smallest number all crossings are down, after it they are up, and the crossing with the smallest number can go either way. So there are at most `2^{p+q+1}` possibilities, and there are at most `p + q` crossings. The number and the direction of a crossing determine `b_i`.

So for `c ≥ 1` and given price numbers `κ_1, …, κ_c` there are at most `∏_j 2^{2κ_j+1}` round trips whose last move is costly and whose costly moves have these price numbers in this order. Every round trip arises from such a one by a cyclic shift, and there are at most `t ≤ 2(κ_1 + ⋯ + κ_c) ≤ ∏_j 2^{2κ_j}` shifts. A round trip with these costly moves has length at least `D_{κ_1} + ⋯ + D_{κ_c}`. So the sum of `e^{−η · length}` over all round trips is at most

`Σ_{c ≥ 1} ( Σ_{κ ≥ 1} 2^{4κ+1} e^{−ηD_κ} )^c ≤ Σ_{c ≥ 1} ( Σ_{κ ≥ 1} 2^{4κ+1} 2^{−5κ−2} )^c = Σ_{c ≥ 1} 2^{−c} = 1`,

where we used `e^{−ηD_κ} ≤ e^{−(5κ+2)} ≤ 2^{−5κ−2}`. Hence `N_B(m) ≤ e^{ηm}` for all `m`, and `r(B) ≤ η`. This proves part 3. ∎

## 5. Proof of part 4

Let `B_j` be a perfect matching as in part 3 for `η = 1/j`. Let `a ∈ ℂ[L]`, and let all recipes in `a` have length at most `R`. By part 2 `limsup ‖a‖_{B_j} ≤ ‖a‖_L`.

For the other direction let `ε > 0`, and let `f ≠ 0` be a function on `L` with finite support such that `‖af‖ ≥ (‖a‖_L − ε)‖f‖`. Let its support lie in the ball `W_s` of all elements of length at most `s`. Let `j ≥ 2(s + 2R)`. By Lemma 1 and part 3 no `h ≠ 1` with `|h| ≤ 2(s + 2R)` satisfies `x · h = x` for a place `x`. So for a fixed `x` the map `w ↦ x · w` is injective on `W_{s+2R}`. Let `f̃` be the function on `Γ` with `f̃(x · w) = f(w)` for `w ∈ W_{s+2R}` and `f̃ = 0` elsewhere. Then `‖f̃‖ = ‖f‖`. For `w ∈ W_{s+R}` and `|g| ≤ R` we have `wg ∈ W_{s+2R}`, so `(af̃)(x · w) = Σ_g a(g) f̃(x · wg) = (af)(w)`. Since `af` is supported in `W_{s+R}`, this gives `‖af̃‖ ≥ ‖af‖ ≥ (‖a‖_L − ε)‖f̃‖`. So `‖a‖_{B_j} ≥ ‖a‖_L − ε` for all large `j`.

Finally let `B` be any perfect matching. If `r(B) = 0`, then `‖a‖_B ≤ ‖a‖_L` for all `a` by part 2, which contradicts part 1. So `r(B) > 0`. ∎
