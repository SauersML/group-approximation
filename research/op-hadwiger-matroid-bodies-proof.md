---
rg: 2
id: op-hadwiger-matroid-bodies-proof
kind: route
title: Random orders for large corank; parallel elements and parts of the dual matroid with many disjoint bases can be split off without loss
target: op-hadwiger-matroid-bodies
requires: [op-zero-one-bodies-scheme-lemma, op-hadwiger-zero-one-skeleton-gap, op-illumination-equals-covering]
---
**Conventions.** `M` is a matroid without loops on a finite set `V`, `d = |V|`, `Q = M^*` its dual, `r` the rank of `Q`. `cl` is the closure in `Q`. For an order of `V` and `j in V` let `U_j` be the set of elements above `j`. For a basis `B` of `M` let `D = V\B`, a basis of `Q`.

That `K_M` is the convex hull of the cubes `[-1,1]^B` is Edmonds' description of the independent set polytope, applied in each orthant. So `K_M` is a body as in [[op-zero-one-bodies-scheme-lemma]], `Δ` is the complex of independent sets, and the facets are the bases.

**(1)** *For a basis `B` and an order the following are equivalent: (i) `B` is good in the sense of the scheme lemma; (ii) no `j in D` is the highest element of `C(j,B)`; (iii) `U_j ⊄ cl(D\{j})` for all `j in D`.* The set `{i in B : i below j} ∪ {j}` is independent in `M` iff it does not contain `C(j,B)`, that is, iff some element of `C(j,B)\{j}` is above `j`. This gives (i) iff (ii). For `i in B`: `i in C(j,B)` iff `(B\{i}) ∪ {j}` is a basis of `M`, iff `(D\{j}) ∪ {i}` is a basis of `Q`, iff `i not in cl(D\{j})`. And no element of `D\{j}` is outside `cl(D\{j})`. This gives (ii) iff (iii).

So a full scheme is a scheme of length `2^d`, and it gives `I(K_M) <= 2^d`. The covering form is [[op-illumination-equals-covering]]. The empty matroid has a full scheme. We also use the words "full scheme" for maps into the orders of `V` in terms of `Q`, by (iii).

## Part 1: random orders

Let `M` have no parallel elements. Give the elements of `V` independent labels `x_i`, uniform in `[0,1]`, and order `V` by the labels. Let `B` be a basis. For `j in D` let `C_j = C(j,B)\{j}` and `m_j = max_{i in C_j} x_i`. As `M` has no loops and no parallel elements, `|C_j| >= 2`. By (1), `B` is good iff `x_j < m_j` for all `j in D`. Given the labels of `B`, these events are independent with probabilities `m_j`. So the probability that `B` is good is the expectation of `Π_{j in D} m_j`. The `m_j` are nonnegative increasing functions of the independent variables `x_i`, `i in B`. By Harris' inequality the expectation of the product is at least

`Π_{j in D} E[m_j] = Π_{j in D} |C_j|/(|C_j|+1) >= (2/3)^r`.

For `s in {0,1}^V` let `1-s` be the opposite vector. Choose such an order for each pair `{s,1-s}`, independently for different pairs, and attach it to both vectors. For a basis `B` and `σ in {0,1}^B` there are `2^r` vectors `s` with `s = σ` on `B`. As `B` is not empty, no two of them are opposite, so their orders are independent. The probability that `B` is good for none of them is at most `(1-(2/3)^r)^{2^r} <= exp(-(4/3)^r) <= 3^{-d}`. If `V` is not a basis, there are fewer than `Σ_{F ⊆ V} 2^{|F|} = 3^d` pairs `(B,σ)`. So with positive probability all are served. If `V` is a basis, every map is a full scheme. By part 1 of the scheme lemma, opposite vectors `s` with the same order give opposite directions. ∎

## Two reductions

**Lemma 1 (parallel elements).** *Let `e,f` be parallel in `M`. If `M\f` has a full scheme, so has `M`.*

*Proof.* For `s in {0,1}^V` let `s'' in {0,1}^{V\{f}}` be the vector with `s''_e = s_f` and `s''_i = s_i` for `i != e,f`. Take the order attached to `s''`, and insert `f` directly above or directly below `e`, such that `e` is above `f` if `s_e = s_f`, and `f` above `e` if `s_e != s_f`. Let `B` be a basis of `M` with prescribed values `σ`. It does not contain both `e` and `f`.

*`e in B`.* `B` is a basis of `M\f`. Choose `s''` with `s'' = σ` on `B` for which `B` is good. This defines `s` by `s_f = s''_e = σ_e`, `s_e = σ_e`, and `s_i = s''_i` otherwise. So `e` is above `f`. For `j != f` nothing has changed, and `C(f,B) = {e,f}` has `e` as highest element.

*`f in B`.* Then `B' = (B\{f}) ∪ {e}` is a basis of `M\f`. Let `σ'_e = σ_f`, `σ' = σ` otherwise. Choose `s''` for `(B',σ')`, and `s_f = s''_e = σ_f`, `s_e = 1-σ_f`. So `f` is above `e`. For `j != e` in `V\B`, `C(j,B)` arises from `C(j,B')` by replacing `e` by `f`, if `e` occurs, and `e` and `f` are neighbours in the order. And `C(e,B) = {e,f}` has `f` as highest element.

*`e,f not in B`.* Choose `s''` for `(B,σ)`, `s_f = s''_e`, and `s_e` arbitrary. For `j != f` nothing has changed. And `C(f,B)` arises from `C(e,B)` by replacing `e` by `f`. An element of `B` above `e` is above `f`. ∎

**Definition.** Let `X ⊆ V`. A *strong order map* for `X` is a map from `{0,1}^X` to the linear orders of `X` such that for each set `E ⊆ X` that is independent in `Q`, and each choice of values on `X\E`, there is `s in {0,1}^X` with these values on `X\E` such that `j in cl(U_j ∪ (E\{j}))` for all `j in E`.

**Lemma 2 (splitting off).** *Let `X ⊆ V` have a strong order map. If `M\X`, the restriction of `M` to `V\X`, has a full scheme, so has `M`.*

*Proof.* The dual of `M\X` is the contraction `Q/X`. To `s = (s_X,s')` attach the order with `X` above `V\X`, ordered inside `X` by the strong order map for `s_X`, and inside `V\X` by the full scheme for `s'`. Let `D` be a basis of `Q`, and let values on `V\D` be prescribed. Let `E = D ∩ X`. As `D` spans `Q`, `D\X` spans `Q/X`; let `D'' ⊆ D\X` be a basis of `Q/X`. Choose `s_X` for `E` by the definition, and `s'` with the prescribed values (and arbitrary values on `(D\X)\D''`) such that `D''` satisfies (iii) in `Q/X`. We check (iii) for `j in D`. Put `H = cl(D\{j})`, so `j not in H`.

*`j in E`.* If `U_j ⊆ H`, then `cl(U_j ∪ (E\{j})) ⊆ H`, so `j in H`, a contradiction.

*`j in D\X`.* Then `X ⊆ U_j`, and we may assume `X ⊆ H`. Then `X ∪ (D\{j})` has rank `r-1`, so `D\X\{j}` does not span `Q/X`, and `j in D''`. The set `cl(X ∪ (D''\{j}))` has rank `r-1` and is contained in `H`, so it is equal to `H`. By the choice of `s'`, the elements of `V\X` above `j` are not all in this set. So `U_j ⊄ H`. ∎

Both reductions lead to matroids without loops, with fewer elements, and with corank at most `r`: the corank of `M\f` is `r-1`, and that of `M\X` is `r - rk_Q(X)`.

**Lemma 3.** *Let `X ⊆ V`, `a = rk_Q(X)`. If `X` contains `a+1` pairwise disjoint sets that span `X` in `Q`, then `X` has a strong order map. In particular this holds for `X = {j}` if `j` is a loop of `Q`, and for two elements of `Q` that are parallel, that is, not loops and of rank 1 together.*

*Proof.* Let `T_0,...,T_a` be the sets. To `s in {0,1}^X` attach an order with `T_i` at the top, `i` the number of ones of `s` modulo `a+1`. Let `E ⊆ X` be independent, so `|E| <= a`. With fixed values on `X\E`, the number of ones takes `|E|+1` consecutive values. `E` meets at most `|E|` of the sets `T_i`. So for some `s` it does not meet `T_i`, and then `cl(U_j) ⊇ cl(T_i) ⊇ X` for all `j in E`. (If `a = 0`, take `T_0 = ∅`.) ∎

**Lemma 4.** *Let `X = {1,2,3,4}` have rank 2 in `Q`, and let any two of its elements be independent. Then `X` has a strong order map.*

*Proof.* Let `u = 1` if `s_1 = s_2`, and `u = 2` otherwise. Let `w = 3` if `s_3 = s_4`, and `w = 4` otherwise. The two highest elements are `u` and `w`, with `u` first if `s_1 + s_3` is even, and `w` first if it is odd. Any two elements span `X`. Let `E` be independent, so `|E| <= 2`.

*`E = {j}`.* Changing `s_j` changes whether `j in {u,w}`. For one value `j not in {u,w}`, and `u,w` are above `j`.

*`E` has one element in `{1,2}` and one in `{3,4}`.* In the same way we can choose both values such that `u,w not in E`.

*`E = {1,2}`.* `w` is fixed. Choose `s_1` such that `s_1+s_3` is odd. Then `w` is the highest element, and for `j in E` the set `U_j ∪ (E\{j})` contains `w` and the other element of `E`. *`E = {3,4}`:* `u` is fixed; choose `s_3` such that `s_1+s_3` is even, and argue in the same way. ∎

**Irreducible matroids.** We call `M` *irreducible* if it has no loops and no parallel elements and no nonempty `X ⊆ V` has a strong order map. By induction on the number of elements, Lemmas 1 and 2 give:

**(2)** *If every irreducible matroid of corank at most `r` has a full scheme, so has every matroid of corank at most `r` without loops.*

**(3)** *An irreducible matroid of corank `r` with `V != ∅` has fewer than `r(r+1)` elements.* Let `X ⊆ V` be a set for which `|V\X| + (r+1) rk_Q(X)` is smallest. For `Y ⊆ X`, comparison of `Y` with `X` gives `|X\Y| >= (r+1)(rk_Q(X) - rk_Q(Y))`. By Edmonds' theorem on disjoint bases, `X` contains `r+1` pairwise disjoint bases of `Q|X`, and `r+1 >= rk_Q(X)+1`. So `X` has a strong order map by Lemma 3, and `X = ∅`. As this holds for every `X` with the smallest value, `V` does not have the smallest value, and comparison of `∅` with `V` gives `d < (r+1)r`.

## Part 2: corank at most 3

By (2) it is enough to treat an irreducible `M` with `r <= 3` and `V != ∅`. By Lemmas 3 and 4, `Q` has no loops and no two parallel elements, and every line (closed set of rank 2) of `Q` has at most three elements. As `M` has no loops, `Q` has no coloops. So `r = 0` is impossible, and so is `r = 1`, as then `d = 1` and the element is a coloop. If `r = 2`, then `V` is a line, so `d <= 3`, and `d = 3` as there are no coloops. Then `M` has rank 1 and three parallel elements, a contradiction. So `r = 3`. Let `n = d-3` be the rank of `M`. It is not 0, and not 1, as `M` has no parallel elements and `d >= 4`.

*`n = 2`, `d = 5`.* `M` has no parallel elements, so any two elements are a basis and `C(j,B) = {j} ∪ B`. Attach to `s` an order whose highest element is `i in {0,...,4}` (we number `V` in this way), the number of ones of `s` modulo 5. For a basis `B` three values are free, so `i` takes four different values, and one of them is in `B`. Then `B` is good.

*`n = 3`, `d = 6`, or `n >= 4`.* Let `t_1,t_2` be the functions of (3) in [[op-hadwiger-zero-one-skeleton-gap-proof]] for `V` and `n`. Attach to `s` an order with `t_1(s), t_2(s)` at the top. For a basis `B` with prescribed values there is `s` with `t_1(s),t_2(s) in B`. Let `j in D = V\B`. Then `cl(D\{j})` is a line. It has at most three elements and contains the two elements of `D\{j}`, so it does not contain both `t_1(s)` and `t_2(s)`. Both are in `U_j`. By (iii), `B` is good. ∎

## Part 3: paving matroids

Let `M` be paving of rank `n >= 4`. The proof of part 1 of [[op-hadwiger-zero-one-skeleton-gap]] for `n >= 4` attaches one order to each `s in {0,1}^V`, so it gives a full scheme. ∎

## Part 4: almost all matroids

By Section 1.1 of R. Pendavingh and J. van der Pol, *On the number of bases of almost all matroids*, https://arxiv.org/abs/1602.04763, the following holds for asymptotically almost all matroids on `{1,...,d}`: they are 3-connected (a theorem of Oxley, Semple, Warshauer and Welsh), and their rank is at most `d/2 + β√d` for each fixed `β > √(ln(2)/2)`. For `d >= 4` a 3-connected matroid has no loops and no parallel elements. With `β = 1` the corank is at least `d/2 - √d`, and `(4/3)^{d/2-√d} >= d ln 3` for large `d`. So part 1 applies. ∎

## Part 5: the finite problem

By (2) it is enough to treat an irreducible `M`; let `r` be its corank. If `r <= 3`, use part 2. If `(4/3)^r >= d ln 3`, use part 1. So let `r >= 4` and `d ln 3 > (4/3)^r`. We have `d < r(r+1)` by (3). It follows that `r <= 21`: if `r >= 22`, then `d ln 3 <= r(r+1) ln 3 <= (4/3)^r`, a contradiction. For the last inequality: at `r = 22` the two sides are `555.9...` and `560.6...`, and when `r` grows by one, the left side grows by the factor `(r+2)/r <= 4/3`.

The rank `n = d-r` of `M` is not 0, as `M` has no loops, and not 1, as it has no parallel elements. If `n = 2`, any two elements form a basis, and we argue as for `n = 2` in part 2: attach to `s` an order whose highest element is the number of ones of `s` modulo `d`; with `r = d-2` free values it takes `d-1` different values, and the `d-2` elements of `D` are not all of them. If `n >= 4` and `M` is paving, use part 3. In all other cases `M` is in the finite list: by Lemmas 3 and 4 the dual has no loops, no parallel elements, and no four elements as in Lemma 4. So `M` has a full scheme by assumption. ∎

**A check by program.** `research/artifacts/op-convex/matroid_recursion.py` runs the reductions of part 2 as a recursion for random matroids of corank at most 3 on at most 8 elements, given by vectors over small fields, and tests the definition of a full scheme. No failure was found; a control with a wrong order in Lemma 1 failed each time. This is a test of the text, not part of the proof.
