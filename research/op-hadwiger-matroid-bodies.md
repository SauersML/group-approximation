---
rg: 2
id: op-hadwiger-matroid-bodies
kind: claim
title: The covering bound 2^d holds for symmetrized matroid bodies of corank at most 3, or without parallel elements and of corank at least 2.41 log_2(d ln 3), so for almost all matroids; the rest reduces to a finite list
artifacts:
  - research/artifacts/op-convex/matroid-body-eight-lamps.svg
---
**Setting.** Let `M` be a matroid without loops on `V = {1,...,d}`, with rank function `rk` and corank `r = d - rk(V)`. Put

`K_M = {x in R^d : Σ_{i in A} |x_i| <= rk(A) for all A ⊆ V}`.

This is the convex hull of the coordinate cubes `[-1,1]^B`, `B` a basis of `M`. `I(K)` is the illumination number. Two elements `e != f` are *parallel* if `rk({e,f}) = 1`.

A *full scheme* for `M` is a map that attaches to each `s in {0,1}^V` a linear order `π^s` of `V` such that for each basis `B` and each `σ in {0,1}^B` there is `s` with `s = σ` on `B` for which no `j in V\B` is the highest element of its fundamental circuit `C(j,B)` in the order `π^s`. If `M` has a full scheme, then `I(K_M) <= 2^d`.

**Statement.** `M` has a full scheme, so `I(K_M) <= 2^d` and `K_M` is covered by `2^d` smaller positive homothets, in each of the following cases.

1. `M` has no parallel elements and `(4/3)^r >= d ln 3`.
2. `r <= 3`.
3. `M` is paving, of rank at least 4.

Moreover:

4. The bound `I(K_M) <= 2^d` holds for asymptotically almost all matroids: the fraction of the matroids on `{1,...,d}` that have no loops and satisfy it tends to 1 as `d -> ∞`.
5. *Reduction to a finite problem.* Suppose that every matroid in the finite list below has a full scheme. Then every matroid without loops has a full scheme.

In case 1, and for asymptotically almost all matroids, the `2^d` directions can be chosen as `2^{d-1}` pairs of opposite directions.

**The main line.** Let `M` have no parallel elements. In a random order,

* a given basis satisfies the condition with probability at least `(2/3)^r`;
* a probability of `2^{-r} · d ln 3` would be enough to choose one order for each sign vector at random, without any further argument, because each basis with its signs is tried by `2^r` sign vectors and there are fewer than `3^d` such pairs.

So one compares `(2/3)^r` with `2^{-r} · d ln 3`. The first is larger as soon as `(4/3)^r >= d ln 3`, that is, `r >= 2.41 log_2(d ln 3)`. This is why a loss can be afforded here. With parallel elements it cannot: if `M` consists of `r` pairs of parallel elements, `K_M` is a parallelotope, and each order is right for exactly one of the `2^r` bases. So the probabilities are `2^{-r}` on average, and nothing is left for a loss. But parallel elements can be removed one by one without any loss.

If the corank is small compared with `log d`, then the dual matroid has small rank and many elements. So some part of it contains many disjoint bases, and this part can be split off, again without loss. What remains is finite.

**What would show that this is the wrong class.**

* One matroid in the list below without a full scheme. This would refute the method, one order for each sign vector, but not the conjecture.
* If the small coranks need lists of cases that grow with the corank. Then the finite problem is finite only in name.

**The finite list.** It consists of the matroids `M` with corank `r`, `4 <= r <= 21`, and `d` elements, where `max(r+3, (4/3)^r/ln 3) <= d < r(r+1)`, with these properties: neither `M` nor its dual has loops or parallel elements; the dual has no four elements of rank 2 any two of which are independent; `M` is not a paving matroid of rank at least 4. The sizes allowed by these inequalities are:

| corank `r` | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|
| elements | 7–19 | 8–29 | 9–41 | 10–55 | 11–71 | 13–89 | 17–109 | 22–131 | 29–155 |

| corank `r` | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 |
|---|---|---|---|---|---|---|---|---|---|
| elements | 39–181 | 52–209 | 69–239 | 91–271 | 122–305 | 162–341 | 216–379 | 288–419 | 383–461 |

*Could a computer finish it?* Not by going through the list. There are 4,886,380,924 matroids of rank 4 with 10 elements up to isomorphism (Matsumoto, Moriyama, Imai and Bremner, https://doi.org/10.1007/s00454-011-9388-y, Theorem 1). Only the duals of a part of them are in the list, but already for corank 4 the list goes up to 19 elements, and the number of matroids grows doubly exponentially with the number of elements (D. Knuth, *The asymptotic number of geometries*, 1974). For a single small matroid the existence of a full scheme can be decided by computer. So the list needs either an explicit rule for each corank, as the one for corank 3, or more reductions. It has not been attacked by computer here.

**Picture.** `research/artifacts/op-convex/matroid-body-eight-lamps.svg` shows `K_M` for the matroid on three elements in which any two form a basis. It is a cuboctahedron with 12 corners. Eight lamps are drawn, one for each sign vector, at the points `(±2.5, ±1.25, ±1.25)` up to the order of the coordinates; the coordinates are numbered 0, 1, 2 here, and the largest one has the number `|s| mod 3`, where `|s|` is the number of plus signs. Each lamp lights two corners, and every corner is lit. (Eight is the bound of the theorem, not the least number for this body.)

**Which matroids.** Binary matroids, so also regular and graphic ones, have been treated for all `d` in [[op-hadwiger-zero-one-largest-facet]], case 3. The cases above do not depend on a field.

**Pairs of opposite directions.** For 1-symmetric bodies, Sun–Vritsiou (https://arxiv.org/abs/2407.10314) prove the conjectured bound with illuminating sets that consist of pairs of opposite directions. They report in Remark 25 that Lassak surmised that this should be possible for all origin-symmetric bodies. Case 1 confirms this for the bodies considered there. No claim is made for the other cases.

**What was known (checked 2026-12-16).** For corank 1 the bound, even with `2^d - 2`, is in Theorem 2 of Sun–Vritsiou, https://arxiv.org/abs/2407.11331, unless `K_M` is a parallelotope. For corank at most 2 it is [[op-hadwiger-zero-one-codim-two]]. So in case 2 the content is corank 3. The bodies of uniform matroids are 1-symmetric: [[op-hadwiger-one-symmetric]]. For `d <= 7` the bound for all these bodies is in [[op-hadwiger-zero-one-dim-seven]]. The searches found no earlier work on illumination for bodies of matroids.

**Not covered.** Matroids that reduce to a matroid in the finite list. So the bound for all matroids is open. The equality case.

## Attempts

On part 5, the coranks 4 to 21. `Q` is the dual matroid; "strong order map" is defined in the proof.

1. **Better counting.** With the exact number of bases, and with lower bounds for the sizes of circuits that follow from the reductions, a computation suggests that the probabilistic argument works for all coranks `>= 19` (a computation, not written as a proof). *Where it breaks:* for small corank there are few sign vectors for each basis (16 for corank 4), and the union bound over all bases and signs is far from sufficient with the probabilities known here. *What would revive it:* for the smallest coranks probably only explicit rules, as for corank 3.
2. **Fewer disjoint bases.** Lemma 3 of the proof needs `rk(X)+1` disjoint bases of `Q|X`. If two disjoint bases were always enough, only matroids with at most `2r-1` elements would remain, so coranks at most 10 and at most 19 elements. Two are necessary. If `X` is the disjoint union of two bases, the condition for one-element sets `E` can be satisfied, by the matroid intersection theorem: one chooses a basis `T(s)` for each `s` such that, for each edge of the cube in direction `j`, exactly one of the two bases at its ends contains `j`; the vector with all entries `1/2` is a fractional solution. For the line with four points, two disjoint bases are enough for all `E` (Lemma 4). *Where it breaks:* for larger `E` one needs a vertex in each face of the cube in the directions `E` for which the order is good, a condition like the existence of a sink. The matroid intersection theorem does not give it. *What would revive it:* a solution of the intersection problem without directed cycles in the faces whose directions are independent sets.
