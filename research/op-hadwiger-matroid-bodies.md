---
rg: 2
id: op-hadwiger-matroid-bodies
kind: claim
title: The covering bound 2^d holds for symmetrized matroid bodies of corank r at most 4, or without parallel elements and with (4/3)^r at least d+2 or r(2 + ln d), so for almost all matroids; the rest reduces to matroids with at most 19 elements
artifacts:
  - research/artifacts/op-convex/matroid-body-eight-lamps.svg
  - research/artifacts/op-convex/matroid_list.py
  - research/artifacts/op-convex/strong_rank3_check.py
  - research/artifacts/op-convex/rank4_enum.py
  - research/artifacts/op-convex/strong_rank4_orders.txt
  - research/artifacts/op-convex/strong_rank4_check.py
  - research/artifacts/op-convex/matroid_num_check.py
---
**Setting.** Let `M` be a matroid without loops on `V = {1,...,d}`, with rank function `rk` and corank `r = d - rk(V)`. Put

`K_M = {x in R^d : Σ_{i in A} |x_i| <= rk(A) for all A ⊆ V}`.

This is the convex hull of the coordinate cubes `[-1,1]^B`, `B` a basis of `M`. `I(K)` is the illumination number. Two elements `e != f` are *parallel* if `rk({e,f}) = 1`.

A *full scheme* for `M` is a map that attaches to each `s in {0,1}^V` a linear order `π^s` of `V` such that for each basis `B` and each `σ in {0,1}^B` there is `s` with `s = σ` on `B` for which no `j in V\B` is the highest element of its fundamental circuit `C(j,B)` in the order `π^s`. If `M` has a full scheme, then `I(K_M) <= 2^d`.

**Statement.** `M` has a full scheme, so `I(K_M) <= 2^d` and `K_M` is covered by `2^d` smaller positive homothets, in each of the following cases.

1. `M` has no parallel elements and `(4/3)^r >= 2 + ln Del(r,d-r)`, where `Del(r,n) = Σ_k C(r,k) C(n,k) 2^k` is the Delannoy number. For this it is enough that `(4/3)^r >= d + 2`, or that `r >= 1` and `(4/3)^r >= r(2 + ln d)`.
2. `r <= 4`.
3. `M` has rank at most 3, or `M` is paving.

Moreover:

4. The bound `I(K_M) <= 2^d` holds for asymptotically almost all matroids: the fraction of the matroids on `{1,...,d}` that have no loops and satisfy it tends to 1 as `d -> ∞`.
5. *Reduction to a finite problem.* Suppose that every matroid in the finite list below has a full scheme. Then every matroid without loops has a full scheme.

**Where a computer is used.** Cases 1 and 3, statement 4, and case 2 for `r <= 3` are proved without a computer. Corank 4 and the finite list use a list of 44 matroids with 8 elements and a table of orders for each of them (Lemma 5 of the proof). The finite list also uses a program that compares numbers. Without Lemma 5 the same program gives a list for the coranks 4 to 8 with at most 20 elements.

In case 1, and for asymptotically almost all matroids, the `2^d` directions can be chosen as `2^{d-1}` pairs of opposite directions.

**The main line.** Let `M` have no parallel elements. In a random order, a given basis satisfies the condition with probability at least `(2/3)^r`. Each basis with its signs is tried by `2^r` sign vectors. If their orders are chosen independently, all of them fail with probability at most `exp(-(4/3)^r)`.

How small must this be? There are up to `3^d` bases with signs, but they do not all interact. A basis `B` with signs `σ` and a basis `B'` with signs `σ'` share a sign vector only if `σ` and `σ'` agree on `B ∩ B'`. So for given `B'` only `2^{|B'\B|}` of the `2^{|B'|}` choices of `σ'` interact with `(B,σ)`, and in total at most `Del(r,d-r)`. By the Lovász local lemma it is enough that `(4/3)^r` is larger than about the logarithm of this number. For fixed `r` it has the order `r ln d`. So a corank `r` a little larger than `log_{4/3} ln d` is enough: it may grow as slowly as the logarithm of the logarithm of the dimension.

With parallel elements there is no room for such a loss: if `M` consists of `r` pairs of parallel elements, `K_M` is a parallelotope, and each order is right for exactly one of the `2^r` bases. But parallel elements can be removed one by one without any loss.

If the corank is smaller, then the dual matroid has small rank and many elements. So some part of it contains many disjoint bases, and this part can be split off, again without loss. What remains is finite.

**What would show that this is the wrong class.**

* One matroid in the list below without a full scheme. This would refute the method, one order for each sign vector, but not the conjecture.
* If the small coranks need lists of cases that grow with the corank. Then the finite problem is finite only in name. Lemma 5 of the proof is a warning: rank 3 has one short argument, but for rank 4 we needed a table for 44 matroids. We do not go on with such lists.

**The finite list.** It consists of the matroids `M` with corank `r` and `d` elements as in the table, with these properties: neither `M` nor its dual has loops or parallel elements; in the dual, a set of rank `a` has at most `2a-1` elements, for `a = 2, 3, 4`; `M` is not paving. In particular the rank `d - r` is at least 4.

| corank `r` | 5 | 6 | 7 | 8 |
|---|---|---|---|---|
| elements `d` | 9–11 | 10–15 | 12–16 | 15–19 |

Binary matroids can be left out too: the proof of case 3 of [[op-hadwiger-zero-one-largest-facet]] gives a full scheme for them.

*Could a computer finish it?* Not by going through the list. There are 4,886,380,924 matroids of rank 4 with 10 elements up to isomorphism (Matsumoto, Moriyama, Imai and Bremner, https://doi.org/10.1007/s00454-011-9388-y, Theorem 1). Only a part of them is in the list (for corank 6), but the list goes up to 19 elements, and the number of matroids grows doubly exponentially with the number of elements (D. Knuth, *The asymptotic number of geometries*, 1974). For a single small matroid the existence of a full scheme can be decided by computer. So the list needs more reductions, or an answer to the question in attempt 2 below. Apart from Lemma 5 it has not been attacked by computer here.

**Picture.** `research/artifacts/op-convex/matroid-body-eight-lamps.svg` shows `K_M` for the matroid on three elements in which any two form a basis. It is a cuboctahedron with 12 corners. Eight lamps are drawn, one for each sign vector, at the points `(±2.5, ±1.25, ±1.25)` up to the order of the coordinates; the coordinates are numbered 0, 1, 2 here, and the largest one has the number `|s| mod 3`, where `|s|` is the number of plus signs. Each lamp lights two corners, and every corner is lit. (Eight is the bound of the theorem, not the least number for this body.)

**Which matroids.** Binary matroids, so also regular and graphic ones, have been treated for all `d` in [[op-hadwiger-zero-one-largest-facet]], case 3. The cases above do not depend on a field.

**Pairs of opposite directions.** For 1-symmetric bodies, Sun–Vritsiou (https://arxiv.org/abs/2407.10314) prove the conjectured bound with illuminating sets that consist of pairs of opposite directions. They report in Remark 25 that Lassak surmised that this should be possible for all origin-symmetric bodies. Case 1 confirms this for the bodies considered there. No claim is made for the other cases.

**What was known (checked 2026-12-16).** For corank 1 the bound, even with `2^d - 2`, is in Theorem 2 of Sun–Vritsiou, https://arxiv.org/abs/2407.11331, unless `K_M` is a parallelotope. For corank at most 2 it is [[op-hadwiger-zero-one-codim-two]]. So in case 2 the content is corank 3 and 4. For rank at most 3 the bound is case 2 of [[op-hadwiger-zero-one-largest-facet]]. The bodies of uniform matroids are 1-symmetric: [[op-hadwiger-one-symmetric]]. For `d <= 7` the bound for all these bodies is in [[op-hadwiger-zero-one-dim-seven]]. The searches found no earlier work on illumination for bodies of matroids.

**Not covered.** Matroids that reduce to a matroid in the finite list. So the bound for all matroids is open. The equality case.

## Attempts

On part 5. `Q` is the dual matroid; "strong order map" is defined in the proof.

1. **Better counting.** A first version used a union bound over all bases with signs, and left the coranks 4 to 21 with up to 461 elements. The local lemma, and two better bounds for the probability that a basis is good, leave the table above. *Where it breaks:* for corank 8 the lower bounds for the quantity `2^r p_B` are between 11 and 14 in the worst cases, and 12.6 to 15.8 is needed. For corank 5 they are below 5 in the worst cases, and 7.5 to 9.2 is needed. *What would revive it:* in the worst cases for corank 8 at least seven of the eight fundamental circuits have three elements. Then `M` has fewer bases than the Delannoy number allows for, and the events are more strongly correlated. Neither is used here. This may settle corank 8, with a list of cases; for corank 5 it looks hopeless, and one needs rules as in Lemma 4.
2. **Fewer disjoint bases (yes for rank at most 4, open from rank 5 on).** Lemma 3 of the proof needs `rk(X)+1` disjoint bases of `Q|X`. *Are two disjoint bases always enough for a strong order map?* Two are necessary. For rank at most 3 the answer is yes, by one short argument (Lemma 4). For rank 4 it is yes, with a computer (Lemma 5). If it is yes for all ranks, only matroids with at most `2r-1` elements remain, and with the table above at most six sizes `(r,d)`: `(5,9)`, `(6,10)`, `(6,11)`, `(7,12)`, `(7,13)`, `(8,15)`.

   *The idea of Lemma 4.* Take an exchange pair `e,f`. The parity of `s_e + s_f` decides which of the two is at the top. The rest is treated in the contraction by the top element, and the pairs used there may depend on the top element. A second value decides which element of the top basis is the lowest one of it; this serves the sets `E` that contain a whole pair. For `E = {e,f}` one needs that for all values of `s` on the other elements at least one of the two contractions leads to a good basis; in rank 3 a parity argument gives this.

   *Where it breaks.* (i) For rank 4, a matroid of rank 3 on six elements remains after the first exchange pair, and its top basis is no longer a choice from two fixed pairs. We found no reason why the two contractions could not both be bad for the same values of `s`. The tables of Lemma 5 show that good maps exist, but not why. (ii) From rank 5 on the plan itself fails for uniform matroids. There each of the `a` pairs must supply the lowest element of the top basis for at least one of the four values of `s` at this pair, whatever the other values are. So `a/4 <= 1`. *What would revive it:* top bases that are not choices from pairs. For one-element sets `E` such a choice of bases `T(s)` exists for each rank, by the matroid intersection theorem: for each edge of the cube in direction `j`, exactly one of the two bases at its ends contains `j`; the vector with all entries `1/2` is a fractional solution. For larger `E` one would need such a solution without directed cycles in the faces whose directions are independent sets.
