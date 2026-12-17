---
rg: 2
id: light-and-sparse-steiner-spanners-proof
kind: route
title: "A pair at a bend gets no road if a road half as long already leads its way; lonely roads are made straight; then edges and length are both optimal"
target: light-and-sparse-steiner-spanners
requires: [light-road-networks-without-logarithm]
---

This page builds on the proof in the paper *Light Steiner spanners in every dimension*, not only on its theorem.

**Theorem.** For every `d ≥ 3` there is a constant `C_d` such that for `0 < ε ≤ 1/2` every set `P` of `n ≥ 2` points in `R^d` has a graph `H` with straight edges, whose vertices contain `P`, with

- `dist_H(a,b) ≤ (1+ε)|ab|` for all `a, b` in `P`,
- at most `C_d ε^(-(d-1)/2) n` edges,
- total length at most `C_d ε^(-d/2) MST(P)`.

**What is used.** [P] = the paper *Light Steiner spanners in every dimension* (`papers/light-steiner-spanners`), with its notation: `θ = sqrt(ε)`, `D = 2^j`, nets `N_j`, places, the light graph `Γ`, `β(q)`, thin places (`β < θ/100`), stages `h_i = c_1 2^(-i) D`, `s_i = φ_i h_i`, routes, `X_i(q)`, `M = MST(P)`. As there it is enough to find stretch `1 + C ε` for `ε ≤ ε_0(d)`.

*Other angles.* We take `φ_i = θ 2^(2i/5)` in place of `θ 2^(i/4)`. The proofs in [P] need only that `φ_i^2 h_i`, `s_i` and `(1+i) φ_i^(-d)` go down geometrically in `i`; the first step now has length at most `C ε^(5/4) D` in place of `C ε^2 D`, and this is still enough in (1), Corollary 8 and Proposition 7(b), because `m ε^(1/4) ≤ C`. So we may use, with the new angles:

- Theorem 4: the sum of `β(q)^2 2^j` over all places is at most `CM`.
- Lemma 5: a route of a net pair `(a',b')` has length at most `(1+C ε)|a'b'|`.
- (U) For each `i`: the sum of `h_i X_i(q)` over all places crowded at depth `k_i` is at most `C (1+i) φ_i^(-d) M`; for every other place `h_i X_i(q) ≤ C D (φ_i^(-1) + β(q)^2 φ_i^(-d))`.
- Corollary 8: for every set of places the cost is at most `C θ^(-1)` times the sum of `2^j`, plus `C θ^(-d) M`.

**Idea.** In [P] every pair at a chosen place gets a road. This wastes edges: a point may get roads in the same direction at `log(1/ε)` sizes. We now give a pair no road if one of its ends already has a road, in almost the same direction, to a point at most half as far. Then the traveller first goes there. Such a hop of length `r` costs `C ε r` more, so hops do not add up to more than `C ε |ab|`.

Notation: `K = ε^(-(d-1)/2)`, `Lg = log2(1/ε)`. A bend (a place that is not thin) is *strong* if `β(q) ≥ 1/Lg`, otherwise *weak*.

## 1. Pairs and direct roads

A pair of class `j` is now any unordered pair of points `a, b` of `P` with `D ≤ |ab| < 2D`. Each pair has one fixed place `q(a,b)` in `N_j`, within `2D` of one of its two points.

*Direct road of (a,b).* Choose `a', b'` in `N_(j+1-m)` within `ε D/2` of `a` and `b`, by a fixed rule, so that `a'` depends only on `a` and `j`, and `b'` only on `b` and `j`. Then `(a',b')` is a pair of net points as in [P], of class `j-1`, `j` or `j+1`, and we build its route.

In the route we choose the directions like this: `w_0` in `V_0` has angle at most `φ_0` to `b'-a'`, and `w_i` is a vector of `V_i` nearest to `w_(i-1)`, by a fixed rule. The angle of `w_i` to `b'-a'` is at most `φ_0 + ... + φ_i ≤ C φ_i`, which is all that the proofs in [P] need. (In the second count of Lemma 14 of [P] the threshold `1/10` for `φ_i` becomes a smaller constant that depends on this `C`; the constant `c_1` in `h_i` is chosen after it.) Now `w_i` determines `w_(i+1), ..., w_I`, and `z_(i-1)` is a function of `z_i` and `w_(i-1)`. So the way from `a'` to `z_0` is determined by `a'` and `w_0`. From the other end `b'` the steps go along `-w_I, ..., -w_0`, with the same vectors, to a point `z'_0`; this way is determined by `b'` and `w_0`.

## 2. Which places are chosen

A thin place `q` is a *gap* if some pair `(a,b)` at `q` has no point of `P` in `B(q,7D)` whose projection to the line `ab` is `a + t(b-a)` with `0.4 ≤ t ≤ 0.6`. As in [P], section 5: the sum of `2^j` over all bends is at most `C θ^(-2) M`, over all gaps at most `CM`. (For gaps: an edge of `Γ` over the middle of `ab` that is at most `D/10` long has an end, a point of `P`, over the part `[0.45, 0.55]`.)

At the start we fix, once for all, a splitting point `p` in `P` as above for every pair whose place is neither a bend nor a gap. It does not depend on what follows. Let `J` be a set of places that contains all bends and gaps, and let `T(a,b)` be the tree of [P]: split pairs until their places are in `J`. All inner nodes have thin places. Let

- `Z(a,b)` = sum of `β(q(v))^2 2^(j(v))` over the inner nodes `v`,
- `B(a,b)` = sum of `|v|` over the leaves `v` whose place is a strong bend.

*Rule.* Start with `J` = bends and gaps. Go through all pairs, by class, in each class by length. If the place of `(a,b)` is not in `J`, and `Z(a,b) > ε|ab|` or `B(a,b) > |ab|/4`, then `(a,b)` *fails*, and we add to `J` all places `q^` of classes `j, ..., j+7` with `|q^ q(a,b)| ≤ 2^10 2^j`.

Later additions turn inner nodes into leaves with thin places, so `Z` and `B` only go down. At the end `Z(a,b) ≤ ε|ab|` and `B(a,b) ≤ |ab|/4` for all pairs whose place is not in `J`.

**Lemma A.** In the tree of a failing pair at most `C` inner nodes have the same place, and at most `C` leaves have the same place.

*Proof.* For inner nodes this is Lemma 10 of [P]. Its proof uses that every inner node `v` below the root was accepted earlier, so `Z(v) ≤ ε|v|`; that is true here. For leaves we go through the same proof.

Let `X` be a set of at least two leaves with the same place `q'` of class `j'`, and `D' = 2^(j')`. No two leaves are nested. As in [P] let `(e,f)` be the lowest common ancestor of `X`, `p` its splitting point, `v_0 = (e,p)`, `v'_0 = (p,f)`, and `v_(i+1)`, `v'_(i+1)` the halves of `v_i`, `v'_i` that contain `p`, as long as `v_i`, `v'_i` are inner nodes. Let `v` in `X` be below or equal to `v_k`, with `k` largest, and `v'` in `X` below or equal to `v'_l`, with `l` largest. By symmetry let `|v_k| ≥ |v'_l|`. We claim `|v_k| ≤ 22D'`.

- *`v = v_k`.* Then `|v_k| = |v| < 2D'`.
- *`v` is strictly below `v_k`.* Then `v_0, ..., v_k` are inner nodes, so their places are thin. The walk of indices starts at `(0,0)`, raises the index of the longer one of `v_i`, `v'_(i')`, and stops when `i = k`. The index `i'` is raised only while `|v'_(i')| ≥ |v_i| > |v_k| ≥ |v'_l|`. So `i' < l` at that moment, and `v'_(i')` is an inner node, too; the walk never has to split a leaf. Sides are compared only at the places of `v_i` with `i < k`, which are thin. If `k = 0`, the walk has no step. That `e` and `f` are on opposite sides of `p` is seen at the place of `(e,f)`, which is thin, because `(e,f)` is an inner node. The end of the proof uses only that the points of the tree below a node are close to its segment, and that all points of `v` and `v'` lie in `B(q',4D')`. Both are true for leaves.

The count at the end is the same: the leaves of `X` below `v_0` are disjoint parts of a path of length at most `(1+C ε) 22D'`, each at least `D'` long, so there are at most 22 of them, and as many below `v'_0`.

**Lemma B.** Each place `q''` belongs to an inner node of the tree of at most one failing place, and each bend `q''` to a leaf of the tree of at most one failing place.

*Proof.* The first part is Lemma 11 of [P]. For the second part let `q_1`, of class `j_1`, and later `q_2`, of class `j_2 ≥ j_1`, fail, both with a leaf at `q''`. As in [P], `|q'' q_1| ≤ 7 2^(j_1)` and `|q'' q_2| ≤ 7 2^(j_2)`. If `j_2 ≤ j_1 + 7`, then `q_2` was added when `q_1` failed, and it cannot fail. If `j_2 ≥ j_1 + 8`, go down in the tree of `q_2` from the root to the leaf at `q''`. This leaf is shorter than `2 2^(j_1)`, because its place `q''` also occurs in the tree of `q_1` and so has class at most `j_1`. The last node `v` on this way with `|v| ≥ 4 2^(j_1)` has `|v| < 10 2^(j_1)`. So its class is `j_1+2` or `j_1+3`, and its place is within `2^10 2^(j_1)` of `q_1`. So this place is in `J`, and `v` is a leaf. But `v` is longer than the leaf at `q''` below it, a contradiction.

**Cost of J.** If a place fails because of `Z`, then `2^j ≤ Z/ε`; by the lemmas and Theorem 4 these places have sum of `2^j` at most `C ε^(-1) M`. If it fails because of `B`, then `2^j ≤ 4B`; by the lemmas these places have sum at most `C` times the sum of `2^j` over all bends, so at most `C θ^(-2) M`. Each failing place adds at most `C` places, each at most `2^7` times larger. Hence

(1) the sum of `2^(j(q))` over `J` is at most `C θ^(-2) M`.

## 3. Which pairs get a direct road

First all places of `J` that are not strong bends are settled, then the pairs of all strong bends together, by increasing length.

- At a place of `J` that is not a strong bend: all pairs get a direct road.
- At a strong bend: `(a,b)` gets a direct road, *unless* there is a *hop*: a point `p` in `P` such that `(a,p)` has a direct road, `|ap| ≤ |ab|/2`, and the angle between `p-a` and `b-a` is at most `θ`; or the same with `a` and `b` exchanged.
- At places outside `J`: none.

`H` is the union of all these routes, after a change in section 6 that makes no way longer. The graph `Γ` is not part of `H`; it is only used to find the places.

## 4. Stretch

**Claim.** `dist_H(a,b) ≤ (1 + C_* ε)|ab|` for all `a, b` in `P`, where `C_*` depends on `d` only and `ε ≤ 1/C_*`.

*Proof* by induction on `|ab|`.

*(a,b) has a direct road.* If `a' != a`, then `|aa'| ≤ ε|ab|/2 < |ab|`, so `dist(a,a') ≤ 2|aa'|` by induction; the same for `b`. With Lemma 5 we get `dist(a,b) ≤ 2 ε|ab| + (1+C ε)(1+ε)|ab| ≤ (1 + C_1 ε)|ab|`, and `C_1` does not depend on `C_*`.

*There is a hop p at a.* Let `r = |ap|`, `L = |ab|`. Then `|pb|^2 ≤ (L-r)^2 + L r θ^2`, and `r ≤ L/2`, so `|pb| ≤ L - r + ε r < L`. By induction

`dist(a,b) ≤ (1+C_1 ε) r + (1+C_* ε)(L - r + ε r) ≤ L + ε (C_1 r + C_*(L-r) + 2r)`,

at most `(1+C_* ε)L` as soon as `C_* ≥ C_1 + 2`.

*The place of (a,b) is not in J.* The leaves of `T(a,b)` form a way from `a` to `b` of length at most `|ab| + C Z(a,b) ≤ (1+C ε)|ab|`. A leaf that is not at a strong bend has a direct road: it costs at most `C_1 ε` times its length more. A leaf at a strong bend is shorter than `ab`, so by induction it costs at most `C_* ε` times its length more, and all these leaves together have length `B(a,b) ≤ |ab|/4`. So

`dist(a,b) ≤ |ab| + (C + 2C_1 + C_*/4) ε|ab|`,

which is enough if `C_* ≥ 2(C + 2C_1)`.

This is where `B` is needed: hops alone may already use up `C_* ε`, and then nothing would be left for the bends of `T(a,b)`.

## 5. Length, before the change

The routes belong to pairs of net points whose places are within `C D` of a place of `J`, with a class that differs by at most 1. So these places have sum of `2^j` at most `C θ^(-2) M`, too, by (1). By Corollary 8 the length is at most `C θ^(-1) θ^(-2) M + C θ^(-d) M ≤ C ε^(-d/2) M`, because `d ≥ 3`.

## 6. Number of edges

*Where routes are counted.* Every route belongs to a pair `(a',b')` of net points. In this section it is counted at the place `q(a',b')` of this net pair, not at the place `q(a,b)` in `J` from which it comes. Call these the *net places*. If a net place has class `j`, then `a'` and `b'` lie in `N_(j-m) ∩ B(q(a',b'),4D)` and `|a'b'| ≥ D`. A net place and the places of `J` from which its routes come are within `C D` of each other, and their classes differ by at most 1. So each net place belongs to at most `C` places of `J`, and the other way round.

**(N) Few net points at all sizes together.** *Call a place `q` of class `j` active if `B(q,4D)` contains two points of `P` at distance at least `D`. For `0 ≤ k ≤ m` the sum of `|N_(j-k) ∩ B(q,5D)|` over all active places of all classes is at most `C(k+1)n`.*

*Proof.* Let `q` be active. At most one point of `N_(j-k) ∩ B(q,5D)` lies in `N_(j+4)`, since `10D < 2^(j+4)`. Every other one leaves the nets between the classes `j-k` and `j+4`. So a fixed point is counted for at most `k+4` classes, for each in at most `C` places. It remains to count the active places. There are two points of `N_(j-3)` within `D/4` of the two given points, so at distance at least `D/2`; both are in `B(q,5D)`, and one of them is not in `N_(j+4)`. So it leaves the nets between `j-3` and `j+4`, and in this way each point of `P` stands for at most `C` active places. All net places are active.

*Remark (the network of [P] itself).* The number of edges at a place is at most `C` times the sum over `i` of `X_i(q)`, plus `C |N_(j-m) ∩ B(q,5D)|`. For each `w` in `V_i` only `C |N_(j-k) ∩ B(q,5D)|` boxes occur, `k = min(k_i, m)`. With (N) and `k_i ≤ Lg + C + i` this gives at most `C K n Lg` edges, if `Γ` has at most `Cn` edges. So the network of [P] is already within the factor `log(1/ε)` of both lower bounds. The rest of this section removes this factor.

**Routes from places that are not strong bends.** Let `q` in `J` be such a place. Then `β(q) < 1/Lg`, so all pairs `(a,b)` at `q` have an angle of at most `C/Lg` to the line `L(q)`, and so have the pairs `(a',b')`. A net place belongs to at most `C` such `q`. So for each net place, each point `a'` and each stage `i` at most `C(1 + 1/(Lg φ_i))^(d-1)` vectors `w_i` occur, and `(a', w_i)` determines `z_i`. There are at most `C Lg` stages. With (N) for `k = m` the number of edges is at most

`C Lg (1 + K Lg^(-(d-1))) Lg n ≤ C K n`, because `d ≥ 3` and `Lg^2 ≤ CK`.

**Few direct pairs at strong bends.** The unit sphere is a union of `CK` cells such that two directions in one cell have an angle of at most `θ`. Fix `a` and a cell. Let `(a,b)` and `(a,b^)` have direct roads at strong bends, both directions in the cell, `|ab| ≤ |ab^|`. Then `|ab| > |ab^|/2`, since otherwise `b` would be a hop for `(a,b^)`. So these pairs have at most two classes. For a class `j` of net pairs let `S_j` be the set of all `(a', w_0)` that occur in routes from strong bends, for the end `a'`. Then

(2) the sum of `|S_j|` over all `j` is at most `C K n`.

Indeed, for a point `a` and a cell there are at most two classes of pairs, so at most two points `a'` and at most four classes of net pairs. For each of them `b'-a'` has an angle of at most `C θ` to the directions in the cell, so at most `C` vectors `w_0` occur. There are `n` points and `CK` cells.

The other ends `b'` are treated in the same way, with their own sets `S'_j` of pairs `(b', w_0)`; this is why the rule for hops is symmetric.

**The change.** Let `i_0 = 2 log2(Lg)`, rounded up, and `T_i = 2^(i/10)`. Let `ε ≤ ε_0(d)` be so small that `i_0 < I`. Fix `j`. The *load* of `(w_i, z_i)` is the number of `(a', w_0)` in `S_j` whose way from `a'` to `z_0` uses it. For `i ≤ i_0` we call `(w_i, z_i)` *light* if its load is less than `T_i`. Now each way from `a'` to `z_0` goes on as before until just before its first light vertex, and from there straight to `z_0`. If it has no light vertex, it does not change. The ways from the ends `b'` are changed in the same way, with `S'_j` and their own loads. Below we count one end.

A way is determined by `(a', w_0)` and has one vertex in each stage. So the loads of the vertices of one stage add up to at most `|S_j|`, even if ways merge and split again. A way that has left at its first light vertex does not come back.

No way gets longer. The angles do not matter any more, since the straight piece replaces a longer part of the way.

*Edges.* Each `(w_i, z_i)` has at most `C` successors `(w_(i-1), z_(i-1))`.

- Stages `i > i_0`: the number of `(w_i, z_i)` in all classes is at most `C |V_i| (min(k_i,m)+1) n ≤ C K 2^(-2i(d-1)/5) (Lg + i) n` by (N). The sum over `i > i_0` is at most `C K n Lg 2^(-4 i_0/5) ≤ C K n`.
- Stages `i ≤ i_0`: at most `|S_j|/T_i` vertices are not light. The sum over `i` and `j` is at most `C K n` by (2).
- Straight pieces: at most one for each element of `S_j`, together at most `C K n`.
- First steps from `a'`: at most `C |V_I| ≤ C` for each point `a'` at each place, together at most `C(m+1)n ≤ CKn` by (N).
- Segments from `z_0` to the other side: at most `C` for each `(w_0, z_0)`, and there are at most `|S_j|` of these.

So `H` has at most `C K n` edges.

*Length of the straight pieces.* A way whose first light vertex is in stage `i` gets a straight piece of length at most `C h_0 = C 2^i h_i`. The number of these ways is at most `T_i` times the number of light vertices of stage `i`. So these pieces have length at most

`C 2^i T_i` times the sum of `h_i X_i(q)` over the net places `q` that belong to strong bends.

By (U) the crowded ones among these places give at most `C (1+i) 2^(i + i/10) φ_i^(-d) M ≤ C (1+i) θ^(-d) 2^(-i/10) M`, since `11/10 - 2d/5 ≤ -1/10`. The sum over `i` is at most `C θ^(-d) M`.

The other ones give at most `C 2^i T_i D (φ_i^(-1) + β^2 φ_i^(-d))`. The second term is summed as before, with Theorem 4. The first one is `C 2^(7i/10) θ^(-1) D`, and the sum over `i ≤ i_0` is at most `C Lg^(7/5) θ^(-1) D ≤ C Lg^3 θ^(-1) D`. Charge it to the strong bend `q^` from which the pair comes: `β(q^) ≥ 1/Lg`, so it is at most `C β(q^)^2 Lg^5 θ^(-1) D ≤ C θ^(-d) β(q^)^2 D`, because `Lg^5 ≤ C θ^(-2)` and `d ≥ 3`. With Theorem 4 the sum is at most `C θ^(-d) M`.

So the length of `H` is at most `C ε^(-d/2) M`. This proves the theorem.
