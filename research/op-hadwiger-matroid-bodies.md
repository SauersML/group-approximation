---
rg: 2
id: op-hadwiger-matroid-bodies
kind: claim
title: The covering bound 2^d holds for symmetrized matroid bodies of corank r at most 3, or without parallel elements and with (4/3)^r at least d+2 or r(2 + ln d), so for almost all matroids; the rest reduces to matroids with at most 22 elements
artifacts:
  - research/artifacts/op-convex/matroid-body-eight-lamps.svg
  - research/artifacts/op-convex/matroid_list.py
---
**Setting.** Let `M` be a matroid without loops on `V = {1,...,d}`, with rank function `rk` and corank `r = d - rk(V)`. Put

`K_M = {x in R^d : Σ_{i in A} |x_i| <= rk(A) for all A ⊆ V}`.

This is the convex hull of the coordinate cubes `[-1,1]^B`, `B` a basis of `M`. `I(K)` is the illumination number. Two elements `e != f` are *parallel* if `rk({e,f}) = 1`.

A *full scheme* for `M` is a map that attaches to each `s in {0,1}^V` a linear order `π^s` of `V` such that for each basis `B` and each `σ in {0,1}^B` there is `s` with `s = σ` on `B` for which no `j in V\B` is the highest element of its fundamental circuit `C(j,B)` in the order `π^s`. If `M` has a full scheme, then `I(K_M) <= 2^d`.

**Statement.** `M` has a full scheme, so `I(K_M) <= 2^d` and `K_M` is covered by `2^d` smaller positive homothets, in each of the following cases.

1. `M` has no parallel elements and `(4/3)^r >= 2 + ln Del(r,d-r)`, where `Del(r,n) = Σ_k C(r,k) C(n,k) 2^k` is the Delannoy number. For this it is enough that `(4/3)^r >= d + 2`, or that `r >= 1` and `(4/3)^r >= r(2 + ln d)`.
2. `r <= 3`.
3. `M` has rank at most 3, or `M` is paving.

Moreover:

4. The bound `I(K_M) <= 2^d` holds for asymptotically almost all matroids: the fraction of the matroids on `{1,...,d}` that have no loops and satisfy it tends to 1 as `d -> ∞`.
5. *Reduction to a finite problem.* Suppose that every matroid in the finite list below has a full scheme. Then every matroid without loops has a full scheme.

In case 1, and for asymptotically almost all matroids, the `2^d` directions can be chosen as `2^{d-1}` pairs of opposite directions.

**The main line.** Let `M` have no parallel elements. In a random order, a given basis satisfies the condition with probability at least `(2/3)^r`. Each basis with its signs is tried by `2^r` sign vectors. If their orders are chosen independently, all of them fail with probability at most `exp(-(4/3)^r)`.

How small must this be? There are up to `3^d` bases with signs, but they do not all interact. A basis `B` with signs `σ` and a basis `B'` with signs `σ'` share a sign vector only if `σ` and `σ'` agree on `B ∩ B'`. So for given `B'` only `2^{|B'\B|}` of the `2^{|B'|}` choices of `σ'` interact with `(B,σ)`, and in total at most `Del(r,d-r)`. By the Lovász local lemma it is enough that `(4/3)^r` is larger than about the logarithm of this number. For fixed `r` it has the order `r ln d`. So a corank `r` a little larger than `log_{4/3} ln d` is enough: it may grow as slowly as the logarithm of the logarithm of the dimension.

With parallel elements there is no room for such a loss: if `M` consists of `r` pairs of parallel elements, `K_M` is a parallelotope, and each order is right for exactly one of the `2^r` bases. But parallel elements can be removed one by one without any loss.

If the corank is smaller, then the dual matroid has small rank and many elements. So some part of it contains many disjoint bases, and this part can be split off, again without loss. What remains is finite.

**What would show that this is the wrong class.**

* One matroid in the list below without a full scheme. This would refute the method, one order for each sign vector, but not the conjecture.
* If the small coranks need lists of cases that grow with the corank. Then the finite problem is finite only in name.

**The finite list.** It consists of the matroids `M` with corank `r` and `d` elements as in the table, with these properties: neither `M` nor its dual has loops or parallel elements; the dual has no four elements of rank 2 any two of which are independent; `M` is not paving. In particular the rank `d - r` is at least 4.

| corank `r` | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|
| elements `d` | 8–19 | 9–22 | 10–21 | 12–21 | 15–21 |

Binary matroids can be left out too, by case 3 of [[op-hadwiger-zero-one-largest-facet]].

*Could a computer finish it?* Not by going through the list. There are 4,886,380,924 matroids of rank 4 with 10 elements up to isomorphism (Matsumoto, Moriyama, Imai and Bremner, https://doi.org/10.1007/s00454-011-9388-y, Theorem 1). Only the duals of a part of them are in the list, but already for corank 4 the list goes up to 19 elements, and the number of matroids grows doubly exponentially with the number of elements (D. Knuth, *The asymptotic number of geometries*, 1974). For a single small matroid the existence of a full scheme can be decided by computer. So the list needs either an explicit rule for each corank, as the one for corank 3, or more reductions. It has not been attacked by computer here.

**Picture.** `research/artifacts/op-convex/matroid-body-eight-lamps.svg` shows `K_M` for the matroid on three elements in which any two form a basis. It is a cuboctahedron with 12 corners. Eight lamps are drawn, one for each sign vector, at the points `(±2.5, ±1.25, ±1.25)` up to the order of the coordinates; the coordinates are numbered 0, 1, 2 here, and the largest one has the number `|s| mod 3`, where `|s|` is the number of plus signs. Each lamp lights two corners, and every corner is lit. (Eight is the bound of the theorem, not the least number for this body.)

**Which matroids.** Binary matroids, so also regular and graphic ones, have been treated for all `d` in [[op-hadwiger-zero-one-largest-facet]], case 3. The cases above do not depend on a field.

**Pairs of opposite directions.** For 1-symmetric bodies, Sun–Vritsiou (https://arxiv.org/abs/2407.10314) prove the conjectured bound with illuminating sets that consist of pairs of opposite directions. They report in Remark 25 that Lassak surmised that this should be possible for all origin-symmetric bodies. Case 1 confirms this for the bodies considered there. No claim is made for the other cases.

**What was known (checked 2026-12-16).** For corank 1 the bound, even with `2^d - 2`, is in Theorem 2 of Sun–Vritsiou, https://arxiv.org/abs/2407.11331, unless `K_M` is a parallelotope. For corank at most 2 it is [[op-hadwiger-zero-one-codim-two]]. So in case 2 the content is corank 3. For rank at most 3 the bound is case 2 of [[op-hadwiger-zero-one-largest-facet]]. The bodies of uniform matroids are 1-symmetric: [[op-hadwiger-one-symmetric]]. For `d <= 7` the bound for all these bodies is in [[op-hadwiger-zero-one-dim-seven]]. The searches found no earlier work on illumination for bodies of matroids.

**Not covered.** Matroids that reduce to a matroid in the finite list. So the bound for all matroids is open. The equality case.

## Attempts

On part 5. `Q` is the dual matroid; "strong order map" is defined in the proof.

1. **Better counting.** A first version used a union bound over all bases with signs, and left the coranks 4 to 21 with up to 461 elements. The local lemma, and two better bounds for the probability that a basis is good, leave the table above. *Where it breaks:* for corank 8 the quantity `2^r p_B` is between 11 and 15 in the worst cases, and 12.6 to 17 is needed. For corank 4 it is at most 16 by definition and can be as small as 3.2, and up to 11.6 is needed. *What would revive it:* in the worst cases for corank 8 at least seven of the eight fundamental circuits have three elements. Then `M` has fewer bases than the Delannoy number allows for, and the events are more strongly correlated. Neither is used here. This may settle corank 8, with a list of cases; for corank 4 it is hopeless, and one needs explicit rules, as for corank 3.
2. **Fewer disjoint bases (open).** Lemma 3 of the proof needs `rk(X)+1` disjoint bases of `Q|X`. *Are two disjoint bases always enough for a strong order map?* Two are necessary. If yes, only matroids with at most `2r-1` elements would remain, and with the table above only six sizes `(r,d)`: `(5,9)`, `(6,10)`, `(6,11)`, `(7,12)`, `(7,13)`, `(8,15)`. Corank 4 would be settled. What is known, for `X` the disjoint union of two bases `T_0`, `T_1`:
   * For the line with four points, two disjoint bases are enough (Lemma 4).
   * For one-element sets `E` the condition can be satisfied, by the matroid intersection theorem: one chooses a basis `T(s)` for each `s` such that, for each edge of the cube in direction `j`, exactly one of the two bases at its ends contains `j`; the vector with all entries `1/2` is a fractional solution.
   * *Induction by an exchange pair.* Let `e in T_0`, `f in T_1` such that `T_0 - e + f` and `T_1 - f + e` are bases. Put `t = e` or `t = f` at the top, according to the parity of `s_e + s_f`, then a strong order map for the contraction `Q/t` on `X \ {e,f}`, and the other one of `e,f` at the bottom. This serves all independent sets `E` that do not contain both `e` and `f`: if `e in E`, choose `s_e` such that `t = f`.

   *Where it breaks:* at the sets `E` that contain both `e` and `f`. Then the top element is in `E` for each `s`, and for the top element nothing is above it, so the condition fails. The value `s_e` is then free and not used. For the four-point line it decides which of two elements comes first; for larger rank we found no such rule. The matroid intersection theorem gives only the sets `E` with one element; for larger `E` one needs a good vertex in each face of the cube in the directions `E`, a condition like the existence of a sink. *What would revive it:* a rule that uses the free value to put an element of `T_0 ∪ T_1` outside `E` on top, or a solution of the intersection problem without directed cycles in the faces whose directions are independent sets. No counterexample was searched for by computer.
