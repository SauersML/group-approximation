---
rg: 2
id: monotone-quantities-on-kazhdan-models-are-constant-proof
kind: route
title: Superlevel sets between two close scales are almost invariant, so in an expander they are almost empty or almost everything
target: monotone-quantities-on-kazhdan-models-are-constant
requires:
  - kun-expander-decomposition-formalized
---

**Lemma.** Let `Q` be an infinite group with property (T), generated as a group by `k_1, ..., k_r`, and let `σ_1, ..., σ_r` be the permutations for `k_1, ..., k_r` in a sofic approximation of `Q` on finite sets `Y` (we drop the index `n`; `o(1)` is for `n -> ∞`). There is `γ > 0` such that the following holds.
Let `ζ` in `(0, 1/4)`, let `q >= r/(γζ)` be an integer, and let `η` in `(0, ζ)` with `(1-η)^{-2q} <= 1 + ζ`. Let `c : Y -> (0, ∞)` satisfy `c(σ_j y) >= (1-η)c(y)` for all `j` and all `y` outside a set `D'` with `|D'| = o(|Y|)`. Then `c(σ_j y) <= (1+ζ)c(y)` for all `j` and all `y` outside a set of size at most `(3(r+1)ζ + o(1))|Y|`.

*Proof.* Let `H` be the graph on `Y` with the edges `{y, σ_j y}`, and let `d` be the number of nontrivial elements among the `k_j` and their inverses. Kun works with `d`-regular graphs. All but `o(|Y|)` points have degree `d` in `H`, and after changing `o(|Y|)` edges `H` is `d`-regular: if `d|Y|` is odd, replace `Y` by two disjoint copies; delete surplus edges at the bad points;
then, for two missing edge ends at `u` and `u'`, delete an edge `{p, p'}` far from everything used so far and add `{u, p}` and `{u', p'}`. So by Kun's Theorem 1 there are `γ > 0` and graphs `H'` on `Y` that differ from `H` in `o(|Y|)` edges and are disjoint unions of graphs with Cheeger constant at least `γ`. Let `V` be the vertex set of one of these pieces, `v = |V|`, and let `e_V` be the number of edges in the symmetric difference of `H` and `H'` that have an end in `V`. The sum of the `e_V` is `o(|Y|)`.
For `S ⊆ V` with `|S| <= v/2`,

    γ|S| <= |∂_{H'} S| <= |∂_H S| + e_V <= Σ_j |σ_j S Δ S| + e_V.                    (1)

No edge of `H'` leaves `V`. So for each `j` at most `e_V` points `y` of `V` have `σ_j y` outside `V`.

Let `β > 0`. All but `o(|Y|)` points lie in sets `V` with `|V ∩ D'| + e_V <= βv`, because the other `V` have total size at most `β^-1 Σ_V (|V ∩ D'| + e_V) = o(|Y|)`. Let `V` be such a set. For real `s` let `V_s = {y ∈ V : c(y) > s}`. If `y` is in `V_s`, not in `D'`, and `σ_j y` is in `V`, then `σ_j y` is in `V_{(1-η)s}`. So `|σ_j V_s \ V_{(1-η)s}| <= βv`, and since `σ_j` is a bijection,

    |σ_j V_s Δ V_s| = 2|σ_j V_s \ V_s| <= 2βv + 2|V_{(1-η)s} \ V_s|.                (2)

Let `m` be the largest value of `c` on `V` with `|{y ∈ V : c(y) >= m}| >= v/2`. Then `{c > m}` and `{c < m}` have at most `v/2` points in `V` each.

*Upper end.* The `q` sets `{y ∈ V : (1-η)^{-l} m < c(y) <= (1-η)^{-l-1} m}`, `0 <= l < q`, are disjoint and contained in `{c > m}`. So one of them has at most `v/(2q)` elements. Put `s = (1-η)^{-l-1} m` for this `l`. The set is `V_{(1-η)s} \ V_s`, and `|V_s| <= v/2`. By (1) and (2), `γ|V_s| <= 2rβv + rv/q + βv`. So `|V_s| <= θv` with `θ = ζ + (2r+1)β/γ`, since `r/(γq) <= ζ`.

*Lower end.* The `q` sets `{y ∈ V : (1-η)^{l+1} m < c(y) <= (1-η)^l m}`, `1 <= l <= q`, are disjoint and contained in `{c < m}`. So one of them has at most `v/(2q)` elements. Put `s = (1-η)^l m` for this `l`, and `S = V \ V_s = {y ∈ V : c(y) <= s}`. It is contained in `{c < m}`, so `|S| <= v/2`. The sets `S` and `V_s` have the same boundary in `H'`, so by (1) and (2) again `γ|S| <= |∂_H V_s| + e_V <= 2rβv + rv/q + βv`, and `|S| <= θv`.

So all `y` in `V` outside a set of size `2θv` satisfy `(1-η)^q m < c(y) <= (1-η)^{-q} m`. If this holds for `y` and for `σ_j y`, then `c(σ_j y) <= (1-η)^{-2q} c(y) <= (1+ζ)c(y)`. The points `y` of `V` for which this fails for some `j` are at most `2θv + r(2θv + βv)`. For `β` small, depending on `ζ`, `r` and `γ`, this is at most `3(r+1)ζv`. ∎

**Part 1 of the theorem.** There the hypothesis holds for every `η > 0`. For `0 < ζ' < ζ` the exceptional set for `ζ` is contained in that for `ζ'`, so its proportion is at most `3(r+1)ζ' + o(1)` for every small `ζ'`, hence `o(1)`.

**Part 2 of the theorem.** The pieces `V` depend only on the permutations, and the number `m = m_V` depends only on `V` and `c`, not on `ζ`. By the last paragraph of the proof, `(1-η)^q m_V < c(y) <= (1-η)^{-q} m_V` for all `y` in `V` outside a set of size `2θv`. Here `(1-η)^{-q} <= (1+ζ')^{1/2}` if the Lemma is used with `ζ'`, and `2θ <= 3ζ'` for `β` small. So for `ζ' < ζ` the exceptional set for `ζ` has proportion at most `3ζ' + o(1)`, for every small `ζ'`, hence `o(1)`.
If the set `Y` was replaced by two disjoint copies in the proof, use the intersections of the pieces with the first copy. If their exceptional sets have proportion `o(1)` in the two copies, they have proportion `o(1)` in the first. ∎
