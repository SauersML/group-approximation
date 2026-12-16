---
rg: 2
id: copying-prices-multiply
kind: claim
title: "The price of copying is submultiplicative: p(MN) <= p(M) p(N), so it has an exponent, and one copying map cheaper than sqrt N makes copying cheaper than sqrt N by a power for all large N"
distinct_from:
  cheap-symmetric-copies-kill-matrix-models: "That excludes matrix models for groups with cheap copies and a mirror. This is about the price itself, for any group, and does not mention matrices."
---

## Definition

Let `G` be a group, `A` a subgroup and `S` a finite set that generates `A`. A *copying map with N copies* consists of elements `g_1, ..., g_N` of `G` and homomorphisms `D, T : A -> A` such that
- each `A_i = g_i A g_i^{-1}` is contained in `A`,
- the `N + 1` subgroups `A_1, ..., A_N, T(A)` commute with each other elementwise,
- `D(a) = (g_1 a g_1^{-1}) ... (g_N a g_N^{-1}) T(a)` for all `a` in `A`.

So `D(a)` does `a` in `N` places at once, and possibly something else, `T(a)`, that does not disturb these places. The *cost* of the map is the largest word length of `D(s)` in `S` and its inverses, for `s` in `S`. The **price of copying** `p(N)` is the least cost of a copying map with `N` copies, and infinity if there is none.

The price belongs to the pair `A < G` and to `S`. It measures words in `A`, not in `G`. This matters: if letters of `G` are counted, even amenable groups can copy cheaply (`cheap-disjoint-copies-in-amenable-groups`). If the centre of `A` is trivial, the `A_i` generate their direct product and `D` is injective. For abelian `A` the notion is empty: `a -> a a^{-1}` costs nothing. So let `A` be nonabelian from now on. Then every cost is at least 1.

The *intrinsic price* of a finitely generated group `A` is defined in the same way with arbitrary injective homomorphisms `f_i : A -> A` in place of the conjugations. For each `N` it is the least price over all groups `G` that contain `A`, since finitely many injective endomorphisms become conjugations in an iterated HNN extension.

## Statement

1. *Generators.* If `S'` is another finite generating set of `A`, then `p_{S'}(N) <= c p_S(N)` for a constant `c` that does not depend on `N`.
2. *Monotone.* `p(N) <= p(N+1)`.
3. *Prices multiply.* `p(MN) <= p(M) p(N)`.
4. *Exponent.* If `p(2)` is finite, the limit `k = lim log p(N) / log N` exists and equals the infimum of `log p(N) / log N` over `N >= 2`. It does not depend on `S`.
5. *Gap at every power.* Let `r > 0`. Either `p(N) >= N^r` for all `N >= 1`, or there is `r' < r` with `p(N) <= c N^{r'}` for all `N`. So no price is of the form `sqrt(N)/log N`, for example.
6. *Finite or infinite.* If `p(2)` is finite, so is `p(N)` for all `N`. Hence `p(2)` is infinite for every group in which the number of pairwise commuting nonabelian subgroups is bounded, for example if `A` is a nonabelian linear group over a field, or a nonabelian torsion-free hyperbolic group. (For linear groups the idea is in Myasnikov and Shumyatsky, *Discriminating groups and c-dimension*, 2002: a group with bounded chains of centralizers that contains its own square is abelian. More groups with infinite `p(2)`, among them all nonabelian finitely generated subgroups of Baumslag-Solitar groups, are in `inner-copying-prices-of-classical-groups`.)
7. *A linear upper bound.* Suppose that `g A g^{-1}` is in `A` for some `g` in `G`, and that there is `c` in `A` such that the subgroups `c^i (g A g^{-1}) c^{-i}`, `i >= 0`, commute with each other elementwise. Then `p(N) <= c' N`.
