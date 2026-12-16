---
rg: 2
id: groups-with-hyperbolic-quotients-have-cheap-tiles-proof
kind: route
title: Give the tile one long element for every colour, and colour the uncovered elements of each coset by Haxell's theorem
target: groups-with-hyperbolic-quotients-have-cheap-tiles
requires:
  - general-type-hyperbolic-actions-are-monotileable
---

In Steps 1 to 5 a tile is a finite set `T` such that `G` is a disjoint union of left translates `cT`. Passing to inverses gives the same sizes for right translates.

## Step 1. Reduction

Let `G/K` be acylindrically hyperbolic. It has a largest finite normal subgroup `E`, and `(G/K)/E` is again acylindrically hyperbolic, without nontrivial finite normal subgroups (Dahmani, Guirardel and Osin, Theorem 6.14; Minasyan and Osin, Lemma 3.9; used in the same way in the proof of Theorem A of MacManus and Mineh, [arXiv 2401.09545](https://arxiv.org/abs/2401.09545)). Replace `K` by the preimage of `E`. So we may assume that `H = G/K` has no nontrivial finite normal subgroup. It acts on a geodesic hyperbolic space `X`, acylindrically and with an action of general type. Let `Λ ⊆ ∂X` be the limit set. We use fact (A) from Step 1 of the proof of `general-type-hyperbolic-actions-are-monotileable`:

(A) `Λ` is infinite without isolated points, and for nonempty open subsets `U, V` of `Λ` there is a loxodromic `h ∈ H` with `h⁺ ∈ U`, `h⁻ ∈ V`. If `O` is a neighbourhood of `h⁻` and `U` one of `h⁺` in `∂X`, then `hⁿ(∂X∖O) ⊆ U` for all large `n`.

**Lemma 1.** *No nontrivial element of `H` fixes every point of a nonempty open subset of `Λ`.*

*Proof.* An isometry that fixes three given points of `∂X`, two of them the ends of a loxodromic element `f`, moves every point of a fixed quasi-axis of `f` by at most a constant `C` that depends only on `X`, `f` and the three points: it moves a coarse centre of the three points by a bounded amount, this centre is close to the axis, and both ends of the axis are fixed. By acylindricity only finitely many elements of `H` do this. (∗)

By (∗) the elements that act trivially on `Λ` form a finite normal subgroup, which is trivial. Now let `b` fix every point of the nonempty open set `O ⊆ Λ`. Choose a loxodromic `h` with `h⁻ ∈ O`, and three different points of `Λ∖{h⁺}`, two of them the ends of a loxodromic `f`. The element `b_j = h^j b h^{-j}` fixes `h^jO` pointwise, and for large `j` this set contains the three points. By (∗) there are `j < k` with `b_j = b_k`. So `h^l`, `l = k − j`, commutes with `b`, and `b = h^{nl} b h^{-nl}` fixes `h^{nl}O` for all `n ≥ 1`. The union of these sets contains `Λ∖{h⁺}`, and `h⁺` is not isolated. So `b` acts trivially on `Λ`, and `b = 1`. ∎

## Step 2. Long elements

Let `F ⊆ G` have `m ≥ 1` elements, and let

    Δ = |FF⁻¹ ∩ K| − 1,   L = max(2, 2Δ + 1).

Write `x ↦ x̄` for the map `G → H`. Fix `o ∈ X` and put `d(x, y) = d_X(xo, yo)`, `|x| = d(1, x)` and `(x|y)_w = ½(d(x,w) + d(y,w) − d(x,y))` for `x, y, w ∈ H`, and `(x|y) = (x|y)_1`. This `d` is a left-invariant pseudometric, and there is `δ ≥ 0` with

(1) `(x|y)_w ≥ min((x|u)_w, (u|y)_w) − δ`.

*There are `M ≥ 1` and elements `z_1, …, z_L ∈ G` with the following properties, for all `i, j`:*

- (P1) `(z̄_i⁻¹|z̄_j⁻¹) ≤ M` and `(z̄_i|z̄_j) ≤ M` for `i ≠ j`;
- (P2) `(b z̄_i|z̄_j) ≤ M` for all `b ≠ 1` in `F̄F̄⁻¹`;
- (P3) `(t⁻¹z̄_i|z̄_j⁻¹) ≤ M` for all `t ∈ F̄`;
- (P4) `|b| ≤ M` for all `b ∈ F̄ ∪ F̄F̄⁻¹`;
- (P5) `|z̄_i| ≥ ℓ` for all `i`, with a number `ℓ > 10(M + δ)`.

*Proof.* This is the choice in Step 3 of the page cited above, with `L` elements in place of two. By Lemma 1 the points of `Λ` that are fixed by some `b ≠ 1` in `F̄F̄⁻¹` form a closed set with empty interior. Choose `p_1, …, p_L ∈ Λ` one after the other outside this set, and `p_j` also outside the finite set of all `bp_i`, `b ∈ F̄F̄⁻¹`, `i < j`. Then `p_i ≠ p_j` for `i ≠ j`, and `bp_i ≠ p_j` for all `b ≠ 1` in `F̄F̄⁻¹` and all `i, j`. Choose `L` different points `q_1, …, q_L ∈ Λ` outside the finite set of all `t⁻¹p_i`, `t ∈ F̄`. These finitely many inequalities are stable under small changes. So by (A) there are loxodromic `h_i ∈ H` with `h_i⁺` near `p_i` and `h_i⁻` near `q_i` that satisfy the same inequalities. Sequences that converge to different points of `∂X` have bounded Gromov products. So (P1), (P2), (P3) hold with one `M` for `h_1^n, …, h_L^n` and all `n ≥ 1`, and we may enlarge `M` to have (P4). Since `|h_i^n| → ∞`, we can choose `n` with (P5). Let `z_i ∈ G` be a lift of `h_i^n`. ∎

Put `T = F ∪ {z_1, …, z_L}`. The elements `z̄_i` are different by (P1) and (P5), and they do not lie in `F̄` by (P4) and (P5). So `|T| = m + L`.

## Step 3. Good colours

Let `x ∈ H`. Call `i` *good for* `x` if `(x⁻¹|z̄_i⁻¹) ≤ M + δ`. By (1) and (P1) at most one `i` is not good. So at least `L − 1` of the `L` indices are good. Let `i` be good for `x`, and `g = x z̄_i⁻¹`, so `x = g z̄_i`. Then

- (2) `|g| = |x| + |z̄_i| − 2(x⁻¹|z̄_i⁻¹) ≥ |x| + ℓ − 2M − 2δ`, and `(g⁻¹|z̄_i) = |z̄_i| − (x⁻¹|z̄_i⁻¹) ≥ ℓ − M − δ`;
- (3) for `j ≠ i`: `(g⁻¹|z̄_j) ≤ M + δ` by (1), (2) and (P1). So `|g z̄_j| ≥ |g| + ℓ − 2M − 2δ`, and for `y = g z̄_j` we have `(y⁻¹|z̄_j⁻¹) = |z̄_j| − (g⁻¹|z̄_j) ≥ ℓ − M − δ`;
- (4) `|g z̄_j| > |x| + 1` for `j ≠ i`, and `|g t| ≥ |g| − M > |x| + 1` for `t ∈ F̄`.

**Lemma 2.** *Let `i` be good for `x`, `i'` good for `x'`, `g = x z̄_i⁻¹`, `g' = x' z̄_{i'}⁻¹`, and `g ≠ g'`. Then there are no `t, t' ∈ T̄` with `t ≠ z̄_i`, `t' ≠ z̄_{i'}` and `gt = g't'`.*

*Proof.* Let `y = gt = g't'`.

*Both in `F̄`.* Then `b = g'⁻¹g = t't⁻¹ ≠ 1` lies in `F̄F̄⁻¹`. By (2) `(1|g z̄_i)_g ≥ ℓ − M − δ`. As `d(g, g') = |b| ≤ M`, also `(g'⁻¹|b z̄_i) = (1|g z̄_i)_{g'} ≥ ℓ − 2M − δ`. By (2) for `g'`, `(g'⁻¹|z̄_{i'}) ≥ ℓ − M − δ`. So `(b z̄_i|z̄_{i'}) ≥ ℓ − 2M − 2δ > M`, against (P2).

*One in `F̄`*, say `t ∈ F̄` and `t' = z̄_j`, `j ≠ i'`. By (3) for `g'`, `(y⁻¹|z̄_j⁻¹) ≥ ℓ − M − δ`. By (2), and as `d(g, y) = |t| ≤ M`, `(y⁻¹|t⁻¹z̄_i) = (1|g z̄_i)_y ≥ ℓ − 2M − δ`. So `(t⁻¹z̄_i|z̄_j⁻¹) ≥ ℓ − 2M − 2δ > M`, against (P3).

*None in `F̄`*, so `t = z̄_j`, `j ≠ i`, and `t' = z̄_{j'}`, `j' ≠ i'`. By (3) `(y⁻¹|z̄_j⁻¹)` and `(y⁻¹|z̄_{j'}⁻¹)` are at least `ℓ − M − δ`. If `j ≠ j'`, this contradicts (P1). If `j = j'`, then `g = y z̄_j⁻¹ = g'`. ∎

## Step 4. Colouring one coset

Choose a well-ordering of `H` in which `x` comes before `y` whenever `⌊|x|⌋ < ⌊|y|⌋`. Go through the elements `x ∈ H` in this order. At stage `x` let `X_x` be the set of all elements of the coset of `K` over `x` that are not yet covered. For each `u ∈ X_x` choose an index `i(u)` that is good for `x`, such that

(C) if `u ≠ v` in `X_x` and `i(u) = i(v) = i`, then `u z_i⁻¹F ∩ v z_i⁻¹F = ∅`.

Then add the translates `u z_{i(u)}⁻¹ T`, `u ∈ X_x`. They cover `X_x`.

*Such a choice exists.* The intersection in (C) is nonempty only if `z_i u⁻¹v z_i⁻¹ ∈ FF⁻¹`. As `u⁻¹v ∈ K∖{1}` and `K` is normal, this is one of `Δ` elements of `FF⁻¹ ∩ K`. So for given `u` and `i` at most `Δ` elements `v` are excluded. Consider the graph whose vertices are the pairs `(u, i)` with `i` good for `x`, where `(u, i)` and `(v, i)` are joined if they violate (C). It has maximal degree at most `Δ`. The pairs with the same `u` form a class with at least `L − 1 ≥ 2Δ` elements, and at least one. Haxell's theorem says: in a finite graph of maximal degree at most `Δ`, whose vertex set is divided into classes of at least `2Δ` elements, one can choose one vertex from each class so that no two chosen vertices are joined (P. E. Haxell, *A condition for matchability in hypergraphs*, Graphs and Combinatorics 11 (1995), 245–248; *A note on vertex list colouring*, Combin. Probab. Comput. 10 (2001), 345–347). For infinitely many classes this follows by compactness, since each class is finite.

## Step 5. The translates are disjoint

Let `c = u z_i⁻¹` and `c' = u' z_{i'}⁻¹` belong to different elements `u ≠ u'`, over `x` and `x'`, and suppose `w = cs = c's'` with `s, s' ∈ T`.

- *`s = z_i` and `s' = z_{i'}`.* Then `u = w = u'`, a contradiction.
- *`s = z_i` and `s' ≠ z_{i'}`.* Then `w = u`, and by (4) for `x'` we have `|x| > |x'| + 1`. So stage `x'` came before stage `x`, and `u` was covered by `c'T` before stage `x`. This contradicts `u ∈ X_x`. The case `s ≠ z_i`, `s' = z_{i'}` is the same.
- *`s ≠ z_i` and `s' ≠ z_{i'}`.* The map `T → T̄` is injective on the `z_j` and separates them from `F`. So `s̄ ≠ z̄_i` and `s̄' ≠ z̄_{i'}`, and by Lemma 2 `c̄ = c̄'`. If `i ≠ i'`, then `x' = c̄ z̄_{i'}` and (4) give `|x'| > |x| + 1`, and in the same way `|x| > |x'| + 1`, a contradiction. So `i = i'` and `x = x'`. Now `s̄ = s̄'`. If `s = z_j`, then `s' = z_j`, so `c = c'` and `u = u'`, a contradiction. If `s, s' ∈ F`, then (C) is violated.

So `G` is the disjoint union of the translates, and `T` is a tile with `m + L` elements that contains `F`.

*Statement 1.* `FF⁻¹` has at most `m(m−1)` elements different from 1. So `Δ ≤ m(m−1)`, and `|T| ≤ m + max(2, 2m(m−1) + 1) = 2m^2 − m + 1` for `m ≥ 2`. *Statement 2.* `Δ ≤ |K| − 1`, so `|T| ≤ m + max(2, 2|K| − 1) ≤ m + 2|K|`. ∎

## Step 6. The lower bound

**Lemma 3.** *Let `B` be an infinite abelian group. There is `κ > 0` such that for every `m ≥ 1` there are finite sets `F, E ⊆ B` with `|F| ≤ m`, `|E| ≥ κm^2` and `E − E ⊆ F − F`.*

*Proof.* For `m = 1` take one point. Suppose first that the orders of the elements of `B` are unbounded, or that there is an element of infinite order. Let `m ≥ 2`, `n = ⌊m/2⌋`, and let `g ∈ B` have order at least `n^2` or infinite order. Put `F = {0, g, …, (n−1)g} ∪ {ng, 2ng, …, n^2 g}` and `E = {0, g, …, (n^2−1)g}`. For `1 ≤ j < n^2` let `a = ⌈j/n⌉`. Then `1 ≤ a ≤ n` and `0 ≤ an − j < n`, so `jg = ang − (an − j)g ∈ F − F`. So `E − E ⊆ F − F`, `|F| ≤ 2n ≤ m` and `|E| = n^2 ≥ m^2/9`.

If the orders are bounded, `B` contains an infinite vector space over a field with `p` elements, `p` prime (let `B` be killed by `p_1⋯p_k`; if all kernels of the maps `x ↦ p_i x` were finite, `B` would be finite). Let `n ≥ 0` be the largest number with `2p^n ≤ m`, or `n = 0` if there is none. Take subspaces `U, V` of dimension `n` with `U ∩ V = 0`, `F = U ∪ V` for `n ≥ 1`, `F = {0}` for `n = 0`, and `E = U + V`. Then `E − E = U + V ⊆ F − F`, and `|E| = p^{2n} ≥ m^2/(4p^2)`. ∎

*Statement 3.* Here we use right translates. Let `A` be the amenable normal subgroup and `B ≤ A` infinite abelian. Given `m`, take `F` and `E` from Lemma 3 (written multiplicatively). Let `T ⊇ F` be a tile, `G = ⊔_{d ∈ D} Td`. The sets `Fd` are disjoint, so `dd'⁻¹ ∉ F⁻¹F ⊇ E⁻¹E` for `d ≠ d'` in `D`, and the sets `Ed` are disjoint too. So for every `s ∈ G` and `u ∈ A`

    Σ_{e ∈ E} 1_D(e⁻¹us) ≤ 1,

and every left-invariant mean `ν` on the bounded functions on `A` satisfies `ν(u ↦ 1_D(us)) ≤ 1/|E|`.

Fix a left-invariant mean `μ` on `A`. For `t ∈ T` let `φ_t(u) = 1_D(t⁻¹u)`, `u ∈ A`. The sets `tD` partition `G`, so `Σ_t φ_t = 1`. We have `t⁻¹u = (t⁻¹ut)t⁻¹`, and `ν_t(ψ) = μ(u ↦ ψ(t⁻¹ut))` is again a left-invariant mean on `A`. So `μ(φ_t) = ν_t(u ↦ 1_D(ut⁻¹)) ≤ 1/|E|`, and `1 = Σ_t μ(φ_t) ≤ |T|/|E|`. Hence `|T| ≥ |E| ≥ κm^2`. As `f_G` is nondecreasing (`G` is infinite) and `|F| ≤ m`, we get `f_G(m) ≥ κm^2`. ∎
