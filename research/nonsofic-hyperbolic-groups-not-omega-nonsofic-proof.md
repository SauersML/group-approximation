---
rg: 2
id: nonsofic-hyperbolic-groups-not-omega-nonsofic-proof
kind: route
title: "Ping-pong between A and a high power of a loxodromic element whose fixed points are outside the limit set of A; the rest is the descending chain condition and closure of soficity under amalgams over amenable groups"
target: nonsofic-hyperbolic-groups-not-omega-nonsofic
requires: []
---

We use: subgroups of sofic groups are sofic; a group with a sofic subgroup of finite index is sofic; a group is sofic if all its finitely generated subgroups are; amalgams and HNN extensions of sofic groups over amenable subgroups are sofic (for amalgams Elek–Szabó, *Sofic representations of amenable groups*, https://arxiv.org/abs/1010.3424, Theorem 1; for HNN extensions over virtually cyclic subgroups, which is all we need, Collins–Dykema, https://arxiv.org/abs/1003.1675, Corollary 3.6). For limit sets see Kapovich–Benakli, *Boundaries of hyperbolic groups*, https://arxiv.org/abs/math/0202286, Section 12 and Proposition 4.2.

## (a)

`A` is non-elementary, since virtually cyclic groups are sofic. So `G` is non-elementary. Let `E` be the kernel of the action of `G` on `∂G`, a finite group, and `N = A ∩ E`. Let `Ω = ∂G − ΛA`, a nonempty open set. For compact `K ⊂ Ω` the set `{a ∈ A : aK ∩ K ≠ ∅}` is finite.

(1) *If `a ∈ G` has finite order and fixes every point of a nonempty open set `U ⊂ ∂G`, then `a ∈ E`.* The attracting fixed points of elements of infinite order are dense, so there is `h` of infinite order with `h^+ ∈ U`. As `a` fixes `h^+`, it is in `E(h)` and fixes `h^-` too, so it commutes with `h^k` for some `k ≥ 1`. So `a` fixes all points of `h^{-jk}U`, `j ≥ 0`. The union of these sets contains `∂G − {h^-}`, which is dense in `∂G`. So `a` acts trivially on `∂G`.

(2) *There is `ξ ∈ Ω` with `aξ ≠ ξ` for all `a ∈ A − N`.* If `a` has infinite order, its fixed points are in `ΛA`. If `a ∈ A − N` has finite order, the set of its fixed points is closed and has empty interior by (1). `A` is countable, so (2) follows from Baire's theorem for the locally compact space `Ω`.

Let `K_0 ⊂ Ω` be a compact neighbourhood of `ξ`. Only finitely many `a ∈ A − N` satisfy `aK_0 ∩ K_0 ≠ ∅`, and `aξ ≠ ξ` for these. So there is a compact neighbourhood `K ⊂ K_0` of `ξ` with `aK ∩ K = ∅` for all `a ∈ A − N`. The pairs `(g^+,g^-)` of fixed points of elements of infinite order are dense in `∂G × ∂G`. So there is `g` with `g^+, g^-` in the interior of `K`. Let `U ∋ g^+`, `V ∋ g^-` be disjoint open subsets of `K`. For some `n ≥ 1` we have `g^n(∂G − V) ⊂ U`. Let `t = g^n`. As `U ⊂ ∂G − V`, it follows that `t^k(∂G − V) ⊂ U` for all `k ≥ 1`, and, taking complements,
`t^{-k}(∂G − U) ⊂ V`. So `t^k(∂G − K) ⊂ K` for all `k ≠ 0`. And `aK ⊂ ∂G − K` for `a ∈ A − N`. By the ping-pong lemma the images of `A` and `t` in `Homeo(∂G)` generate the free product `(A/N) * ⟨t̄⟩`; note that `A/N` is infinite, `t̄` has infinite order, and `∂G − K ≠ ∅`.

The subgroups `A_j = ⟨A, t^{2^j}⟩`, `j = 0, 1, 2,...`, have the images `(A/N) * ⟨t̄^{2^j}⟩`, which form a strictly descending chain. So `A_0 > A_1 > A_2 > ...` is strictly descending. All `A_j` contain `A`, so they are non-sofic. Hence `G` is ω-non-sofic.

*The example.* If a quasiconvex subgroup `H` has `ΛH = ∂G` in a non-elementary hyperbolic group, then `H` acts cocompactly on the hull of `ΛH`, which is within bounded distance of all of `G`, so `H` has finite index.

## (b)

1 is (a). For 2, note that `G` is non-elementary. Suppose that `G` splits nontrivially over a virtually cyclic subgroup. If the vertex groups were sofic, `G` would be sofic. So there is a non-sofic vertex group `B`. It has infinite index in `G`: a nontrivial splitting gives an infinite minimal tree with one or two orbits of vertices; if `B` had finite index, it would have a bounded orbit of vertices in this tree, so `G` would have a bounded orbit and a fixed point. `B` is quasiconvex, since the edge groups are virtually cyclic and hence quasiconvex (Bowditch, *Cut points and canonical splittings of hyperbolic groups*, Proposition 1.2). This contradicts (a). By Stallings' theorem `G` is one-ended.

3. Otherwise every finite-index subgroup of `G` has a proper subgroup of finite index, and there is an infinite strictly descending chain of finite-index subgroups. All of them are non-sofic, because `G` is, a contradiction.

4. Let `B` be a non-sofic subgroup of `G`. If it contained no minimal non-sofic subgroup, every non-sofic subgroup of `B` would have a proper non-sofic subgroup, and we would get an infinite strictly descending chain. A minimal non-sofic group `M` has a finitely generated non-sofic subgroup, which must be `M`. ∎
