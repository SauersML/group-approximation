---
rg: 2
id: groups-containing-v-have-linear-tile-cost-proof
kind: route
title: Several attracting points for every added element, and a door that weighs less than the rest of every room
target: groups-containing-v-have-linear-tile-cost
requires: []
---

`X` is the Cantor set, and `G` is a group of homeomorphisms of `X` with the property (Spreading). *Clopen* means closed and open. For `A ⊆ X` and `t ∈ G` let `t⁻¹A` be the image of `A` under `t⁻¹`.

## Step 0. The groups in the list have the property

If a group has the property, so has every larger group of homeomorphisms. The group of all homeomorphisms contains `V`.

*`V_{n,r}`.* Here `X` is a disjoint union of `r` copies of `{0, …, n−1}^ℕ`, and `V_{n,r}` consists of all homeomorphisms that cut `X` into finitely many cones and map them by replacing prefixes to the cones of another partition. (`V = V_{2,1}`.) A cone can be cut into `n` cones. So every nonempty clopen set is a disjoint union of `a` cones for some `a ≥ 1`, and then also of `a + (n−1)`, `a + 2(n−1)`, … cones. For a partition of the whole of `X` into cones, the number of cones is congruent to `r` modulo `n − 1`. Let `A_0, …, A_s` and `O_1, …, O_s` be given. Let `A_j`, `j ≥ 1`, be a union of `a_j` disjoint cones. Choose a cone in `O_j` that is not the whole of `O_j`, cut it into at least `a_j` cones, and let `W_j` be the union of `a_j` of them. Then `X ∖ (W_1 ∪ … ∪ W_s)` is nonempty and clopen. The numbers of cones in partitions of this set and of `A_0` are both congruent to `r − a_1 − … − a_s`. After cutting further they are equal. So some `g ∈ V_{n,r}` maps `A_j` onto `W_j` for all `j ≥ 1`, and `A_0` onto the rest.

*Brin's groups `dV`.* The same argument works with bricks (products of `d` cones of `{0,1}^ℕ`) in place of cones. A brick can be cut into two, so the numbers can be increased by 1, and any two partitions of `X` into the same number of bricks are related by an element of `dV`. (Some authors allow only partitions that arise by halving bricks again and again. This gives the same group. Cut the source into a fine grid of equal bricks, then cut the images further to a fine grid of the target, and carry these cuts back. Now both partitions arise by halving.)

## Step 1. The points

Let `F ⊂ G` have `m ≥ 2` elements. If `f ≠ f'` are in `F`, the set of all `y` with `f⁻¹y ≠ f'⁻¹y` is open and nonempty. Hence `m − 1` points are enough to separate `F`: start with all of `F` in one class, and as long as some class has two elements `f ≠ f'`, choose `y` with `f⁻¹y ≠ f'⁻¹y`, and divide every class according to the values `f⁻¹y`. Each point increases the number of classes. So `s ≤ m − 1`. Also `s ≥ 1`.

Let `n = 2s` and `I = {1, …, n}`. If points `y_1, …, y_s` separate `F`, then so do all points sufficiently near to them, since there are finitely many pairs. As `X` has no isolated points, we can choose for every `i ∈ I` points `y^i_1, …, y^i_s` that separate `F`, such that

**(1)** `f⁻¹y^i_j ≠ f'⁻¹y^k_l` for all `f, f' ∈ F` and all `(i, j) ≠ (k, l)`.

Indeed, choose the points one after the other; each has to avoid finitely many points.

## Step 2. Rooms, doors and the added elements

Let `Y` be the finite set of all points `f⁻¹y^i_j`. Choose a partition of `X` into nonempty clopen sets `K_1, …, K_s` (the *rooms*). In every room `K_j` choose two disjoint nonempty clopen sets that do not meet `Y` and do not fill `K_j`. This gives `n = 2s` pairwise disjoint sets, the *doors* `R_1, …, R_n`. For `i ∈ I` put `K^i_j = K_j ∖ R_i`. So `R_i, K^i_1, …, K^i_s` is a partition of `X` into nonempty clopen sets.

Choose open neighbourhoods `O^i_j` of the points `y^i_j` so small that the following holds for all `f, f' ∈ F`:

- the sets `O^i_j` are pairwise disjoint, and `f⁻¹O^i_j` meets no door;
- `f⁻¹O^i_j ∩ f'⁻¹O^k_l = ∅` whenever `f⁻¹y^i_j ≠ f'⁻¹y^k_l`.

By (Spreading) there is `z_i ∈ G` with `W^i_j := z_iK^i_j ⊆ O^i_j` for all `j`. Put `W^i = W^i_1 ∪ … ∪ W^i_s = z_i(X ∖ R_i)`. Then `z_iR_i = X ∖ W^i`. The sets `W^1, …, W^n` are pairwise disjoint. So

**(2)** `z_a⁻¹W^i ⊆ R_a` for `a ≠ i`.

Put `T = F ∪ {z_1, …, z_n}`. For `t ∈ T` and `i ∈ I` with `t ≠ z_i` call `t⁻¹W^i` the *piece* with label `(i, t)`, and `t⁻¹W^i_1, …, t⁻¹W^i_s` its *parts*. By (2) and the choice of the `O^i_j`, a piece with `t ∈ F` meets no door, and a piece with `t = z_a` lies in the door `R_a`.

*`T` has `m + n` elements.* Let `i ∈ I`, and choose `k ≠ i` in `I`. The piece `z_i⁻¹W^k` lies in a door and `f⁻¹W^k` does not, so `z_i ∉ F`. If `z_a = z_b` with `a ≠ b`, then `R_b ⊇ z_b⁻¹W^a = z_a⁻¹W^a = X ∖ R_a`, which is false, because the two doors do not fill `X`.

**Lemma 1.** *Let `P` and `P'` be pieces with different labels `(i, t) ≠ (k, t')`. Then `P` has a part that is disjoint from `P'`, and `P'` has a part that is disjoint from `P`.*

*Proof.* If `t ∈ F` and `t' = z_a`, or conversely, or if `t = z_a` and `t' = z_b` with `a ≠ b`, then `P ∩ P' = ∅`. If `t = t'`, then `i ≠ k`, so `W^i ∩ W^k = ∅` and `P ∩ P' = ∅`. There remains the case of `t ≠ t'`, both in `F`. If `i ≠ k`, then `P ∩ P' = ∅` by (1). If `i = k`, there is `j` with `t⁻¹y^i_j ≠ t'⁻¹y^i_j`. By (1) also `t⁻¹y^i_j ≠ t'⁻¹y^i_l` for `l ≠ j`. So the part `t⁻¹W^i_j` is disjoint from `P'`. In the same way the part `t'⁻¹W^i_j` is disjoint from `P`. ∎

## Step 3. Weights

Let `μ` be a probability measure on the Borel sets of `X` for which every nonempty open set has positive measure. For `g ∈ G` and a clopen set `A` let `ν_g(A) = μ(gA)`. This is the *weight* of `A` seen from `g`. It is additive, and positive for `A ≠ ∅`. We have `ν_{gh}(A) = ν_g(hA)`.

Let `x ∈ G`. An index `i ∈ I` is *good* for `x` if

**(3)** `ν_x(R_i) < ν_x(K^i_j)` for all `j = 1, …, s`.

**Lemma 2.** *Every `x ∈ G` has a good index.*

*Proof.* Let `K_j` be a room for which `w = ν_x(K_j)` is smallest. Its two doors do not fill it, so one of them, `R_i`, has `ν_x(R_i) < w/2`. Then `ν_x(K^i_j) = w − ν_x(R_i) > w/2 > ν_x(R_i)`. For `l ≠ j` we have `K^i_l = K_l`, and `ν_x(K_l) ≥ w > ν_x(R_i)`. ∎

Choose a good index `i(x)` for every `x ∈ G`, and put `c_x = x z_{i(x)}⁻¹`. The translate `c_xT` contains `x`. Its other elements `c_xt`, `t ∈ T`, `t ≠ z_{i(x)}`, are the *children* of `x`.

**Lemma 3.** *Let `g = c_xt` be a child of `x`, let `i = i(x)`, and let `P = t⁻¹W^i` be the piece with label `(i, t)`. Then the parts of `P` have the weights `ν_g(t⁻¹W^i_j) = ν_x(K^i_j)`, and `ν_g(X ∖ P) = ν_x(R_i)`. So, seen from `g`, the complement of `P` weighs less than every part of `P`.*

*Proof.* We have `gt⁻¹ = c_x = xz_i⁻¹`. So `ν_g(t⁻¹A) = μ(xz_i⁻¹A) = ν_x(z_i⁻¹A)` for every clopen set `A`. Take `A = W^i_j` and `A = X ∖ W^i`. The last sentence is (3). ∎

**Lemma 4.** *Every `g ∈ G` is a child of at most one `x`.*

*Proof.* Let `g = c_xt = c_{x'}t'` be a child of `x` and of `x'`, and let `P, P'` be the pieces with labels `(i, t)`, `(k, t')`, where `i = i(x)` and `k = i(x')`. If the labels are equal, then `c_x = gt⁻¹ = c_{x'}` and `x = c_xz_i = x'`. Suppose that they are different. By Lemma 1 there is a part `Q` of `P` that is disjoint from `P'`, and a part `Q'` of `P'` that is disjoint from `P`. By Lemma 3, used twice,

    ν_g(Q) ≤ ν_g(X ∖ P') < ν_g(Q') ≤ ν_g(X ∖ P) < ν_g(Q),

a contradiction. ∎

**Lemma 5.** *There is no cycle `g_0, g_1, …, g_q = g_0`, `q ≥ 1`, in which every `g_{r+1}` is a child of `g_r`.*

*Proof.* If `g` is a child of `x`, then `x` is unique by Lemma 4. Put `e(g) = ν_x(R_{i(x)})`. We show that `e(h) < e(g)` if `h` is a child of `g` and `g` is a child of some `x`. This excludes cycles.

Let `P = t⁻¹W^i` be the piece of `g` as in Lemma 3. So `e(g) = ν_g(X ∖ P)`. Let `k = i(g)`. So `e(h) = ν_g(R_k)`. It is enough to show that `R_k` is disjoint from `P` and that `P ∪ R_k ≠ X`.

If `t ∈ F`, then `P` meets no door. So `R_k ∩ P = ∅`, and another door is disjoint from `P ∪ R_k`.

If `t = z_a`, then `P ⊆ R_a`. By Lemma 3, `ν_g(R_a) ≥ ν_g(P) > ν_g(X ∖ P) ≥ ν_g(X ∖ R_a) ≥ ν_g(K^a_1)`. So `a` is not good for `g`, and `k ≠ a`. Hence `R_k ∩ P = ∅`. As two doors do not fill `X`, `P ∪ R_k ≠ X`. ∎

## Step 4. The tiling

Join every `x ∈ G` by an arrow to each of its children. By Lemmas 4 and 5 this graph is a forest, and every vertex has at most one parent. We choose a set `S ⊆ G` such that

**(4)** `g ∈ S` if and only if `g` has no parent in `S`.

This is possible in each component separately. If a component has a vertex `r` without parent, every vertex of it is reached from `r` by exactly one path along the arrows. Let `S` contain the vertices for which this path has even length. If every vertex of a component has a parent, choose a vertex `v_0` in it. Every vertex `g` of the component has a common ancestor with `v_0`, where a vertex counts as its own ancestor. Let `S` contain those `g` for which the distances of `g` and of `v_0` from a common ancestor have an even sum. This does not depend on the choice of the ancestor, and (4) holds.

The translates `c_xT` with `x ∈ S` cover `G`: an element of `S` lies in its own translate, and every other `g` is a child of an element of `S`. They are pairwise disjoint. Let `g ∈ c_xT ∩ c_{x'}T` with `x ≠ x'` in `S`. If `g` is a child of both, this contradicts Lemma 4. If `g = x`, then `g` is a child of `x' ∈ S`, against (4). The case `g = x'` is the same. In particular different `x ∈ S` have different `c_x`.

So `T` is a tile with `m + 2s ≤ m + 2(m − 1) = 3m − 2` elements that contains `F`. For `m = 1` the set `F` itself is a tile. This proves 1 and 2. ∎

**Remark.** The measure `μ` need not be related to `G` in any way. Only additivity and positivity of the weights are used.
