---
rg: 2
id: op-small-tiles-in-groups-containing-v-proof
kind: route
title: Pull a partition of the Cantor set back to the group along one orbit, and use induction on the number of elements
target: op-small-tiles-in-groups-containing-v
requires: []
---

Groups act on the left. Let `X = {0,1}^N`. For `W ⊆ X` let `G_W` be the group of all `g ∈ G` with `gx = x` for all `x ∉ W`. Then `gW = W` for `g ∈ G_W`, and `G_X = G`.

## Step 1. Tiles from an action

**Lemma 1.** Let a group `G` act on a nonempty set `Y`, let `U ⊆ Y`, and let `g_1, …, g_k ∈ G` be such that `Y = g_1U ⊔ … ⊔ g_kU`. Let `L ≤ G` be a subgroup with `hU = U` for all `h ∈ L`, and let `T_0` be a tile of `L`. Then `T = g_1T_0 ∪ … ∪ g_kT_0` is a tile of `G`, and `|T| = k|T_0|`.

*Proof.* Fix `y ∈ Y` and put `P = {p ∈ G : py ∈ U}`. Then `g_jP = {g ∈ G : gy ∈ g_jU}`, so `G = g_1P ⊔ … ⊔ g_kP`. Since `hP = P` for `h ∈ L`, the set `P` is a disjoint union of cosets `Lr`, `r ∈ R`. It is not empty, since `G` is not. Let `L = ⊔_{c ∈ C} T_0c`. Then `P = ⊔_{c,r} T_0cr` and

    G = ⊔_{j,c,r} g_jT_0cr = ⊔_{c,r} T·cr.

All the sets `g_jT_0cr` are disjoint, so the `g_jT_0` are disjoint and `|T| = k|T_0|`. ∎

## Step 2. Moving clopen sets

*Claim.* Let `W ⊆ X` be nonempty and clopen, and let `A, B ⊆ W` be clopen, nonempty and different from `W`. Then `gA = B` for some `g ∈ V` that is the identity outside `W`.

*Proof.* Every nonempty clopen set is a finite disjoint union of cones, and to divide one cone into two raises the number of cones by 1. So `A` and `B` can be partitioned into the same number of cones, and also `W∖A` and `W∖B`. Map cones to cones by replacing prefixes, and take the identity outside `W`, which is empty or a finite union of cones. ∎

## Step 3. Choice of a small set

**Lemma 2.** Let `W ⊆ X` be nonempty and clopen, and let `F ⊆ G_W` be finite with at least two elements. Then there is a nonempty clopen `U ⊆ W` such that

- for `f, f' ∈ F` either `f = f'` on `U` or `fU ∩ f'U = ∅`, and the second case occurs;
- the sets `fU`, `f ∈ F`, do not cover `W`.

*Proof.* Different elements `f_1, f_2 ∈ F` agree outside `W`, so they differ on `W`. For `f, f' ∈ F` the set `E = {x ∈ W : fx = f'x}` is closed, so `(W∖E) ∪ int E` is open and dense in `W`. The finitely many sets of this kind and the nonempty open set `{x ∈ W : f_1x ≠ f_2x}` have a common point `x`. For each pair `f, f'` either `f = f'` near `x`, or `fx ≠ f'x`, and then `f` and `f'` map a small neighbourhood of `x` to disjoint sets. As `W` is infinite, there is a point `y ∈ W` outside the finite set `Fx`, and `y ∉ fU` for all `f ∈ F` if `U` is a small neighbourhood of `x`. So every small enough clopen neighbourhood `U ⊆ W` of `x` has both properties. ∎

## Step 4. The induction

We show by induction on `m`: for every nonempty clopen `W ⊆ X`, every set `F ⊆ G_W` of `m` elements lies in a tile of `G_W` with at most `3^{m−1}` elements. For `W = X` this is statement 1.

For `m = 1` the set `F` is a tile. Let `m ≥ 2`, and assume the statement for all smaller numbers. Take `U` from Lemma 2. Let `U_1, …, U_c` be the different sets among the `fU`, `f ∈ F`. They are pairwise disjoint, `c ≥ 2`, and `U_{c+1} = W ∖ (U_1 ∪ … ∪ U_c)` is clopen and not empty. For `j ≤ c` choose `g_j ∈ F` with `g_jU = U_j`. The sets `U` and `U_{c+1}` are nonempty and different from `W` (`U ≠ W`, because the `fU` do not cover `W`), so by Step 2 there is `g_{c+1} ∈ G_W` with `g_{c+1}U = U_{c+1}`. So `W = g_1U ⊔ … ⊔ g_{c+1}U`.

Let `L = G_{W∖U}`. These are the elements of `G_W` that fix `U` pointwise. The set `W∖U` is nonempty and clopen. Let `F'` be the set of all `g_j^{-1}f` with `j ≤ c`, `f ∈ F` and `fU = U_j`. For these `f = g_j` on `U`, so `F' ⊆ L`. Each `j ≤ c` contributes the identity once, for `f = g_j`. So `1 ≤ |F'| ≤ 1 + (m − c) ≤ m − 1`. By the induction hypothesis for `W∖U`, the set `F'` lies in a tile `T_0` of `L` with at most `3^{m−c}` elements.

By Lemma 1 for the action of `G_W` on `W`, the set `T = g_1T_0 ∪ … ∪ g_{c+1}T_0` is a tile of `G_W`. If `f ∈ F` and `fU = U_j`, then `f = g_j(g_j^{-1}f) ∈ g_jT_0`. So `F ⊆ T`. Finally

    |T| = (c+1)|T_0| ≤ (c+1)·3^{m−c} ≤ 3^{m−1},

because `c + 1 ≤ 3^{c−1}` for `c ≥ 2`. ∎

## Step 5. Statement 2

Suppose `G = ⊔_{d ∈ D} {d, gd}`, where `g` has odd order `q > 1`. Take `d ∈ D`. The coset `⟨g⟩d` has `q` elements, and every set `{d', gd'}` lies in one coset of `⟨g⟩`. So `⟨g⟩d` is a disjoint union of sets with two elements, and `q` is even. This is a contradiction. An element of order 3 in `V` permutes the cones of `00`, `01` and `10` cyclically and fixes the cone of `11`. ∎
