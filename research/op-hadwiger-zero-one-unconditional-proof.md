---
rg: 2
id: op-hadwiger-zero-one-unconditional-proof
kind: route
title: Directions with weights 1,2,4,... along a linear order turn the problem into assigning an order to each sign vector
target: op-hadwiger-zero-one-unconditional
requires: []
artifacts: [research/artifacts/op-convex/zero_one_unconditional_dim5.py]
---
## 1. Setting

Write `[d] = {1,...,d}` and `1_F = Σ_{i in F} e_i`. Let `Δ = {F ⊆ [d] : 1_F in K}`. As `K` is invariant under sign changes, it is closed under decreasing the absolute values of coordinates: `x in K` and `|y_i| <= |x_i|` for all `i` imply `y in K` (`y` is in the convex hull of the sign changes of `x`). So `Δ` is a simplicial complex. All `{i}` are in `Δ`: since `K` has interior points, some extreme point has `i`-th coordinate `±1`. The extreme points of `K` are among the points `σ` with support `F in Δ` and entries `±1` on `F`; if `F` is not a facet (maximal face) of `Δ`, say `F ∪ {j} in Δ`, such a point is the midpoint of two points of `K`. So every extreme point has the form

`x = Σ_{i in F} σ_i e_i`, with `F` a facet of `Δ` and `σ in {±1}^F`. (1)

For `x in ∂K` let `N(x)` be the set of nonzero `n` with `n·z <= n·x` for all `z in K`. As usual, `u` illuminates `x` iff `u·n < 0` for all `n in N(x)` (if no `x+tu`, `t > 0`, is in `int K`, separate the open ray from `int K`). We say `y` *serves* `x` if `y·n > 0` for all `n in N(x)`; then `-y` illuminates `x`. If `x in ∂K` is a convex combination with positive coefficients of extreme points `x_k`, then `N(x) ⊆ N(x_k)` for each `k`. So it is enough to serve all points (1).

## 2. Good orders

Let `π` be a linear order on a finite set `V`, `Δ` a simplicial complex on `V` with all `{v} in Δ`, and `G in Δ`. Call `G` **good for `π`** if for every `j in V\G`

`{i in G : i below j} ∪ {j} in Δ`. (2)

**(2.1)** *If `G' ⊆ G in Δ` and `G` is good for `π`, then so is `G'`.* For `j not in G`, the set in (2) becomes smaller. For `j in G\G'`, it is a subset of `G`. (This is a side remark; it is not used below.) ∎

**(2.2)** *Let `V = [d]`, `F` a facet of `Δ` that is good for `π`, `x` as in (1), and `s in {±1}^d` with `s_i = σ_i` on `F`. Let `w_i = 2^{p(i)}`, where `p(i) in {1,...,d}` is the position of `i` in `π`, counted from the lowest. Then `y = (s_iw_i)_i` serves `x`.*
*Proof.* Let `n in N(x)`. By symmetry we may assume `σ_i = 1` on `F`, `x = 1_F`. Comparing `x` with the point obtained by changing the sign of its `i`-th coordinate gives `n_i >= 0` for `i in F`. For `j not in F` let `L = {i in F : i below j}`. By (2), `1_L ± e_j in K`, so `Σ_{i in L}n_i + |n_j| <= n·x = Σ_{i in F}n_i`, that is `|n_j| <= Σ_{i in F, i above j} n_i`. Hence
`y·n >= Σ_{i in F}w_in_i - Σ_{j not in F}w_j|n_j| >= Σ_{i in F} n_i (w_i - Σ_{j not in F, j below i} w_j)`,
and each bracket is positive because `w_i` is larger than the sum of all weights at lower positions. So `y·n >= 0`, with equality only if `n_i = 0` for all `i in F`; then also `n_j = 0` for `j not in F`, and `n = 0`, impossible. ∎

A **scheme** for `Δ` on `V` is a list of pairs `(π,s)`, `π` a linear order on `V`, `s in {±1}^V`, such that for every facet `F` of `Δ` and every `σ in {±1}^F` there is a pair in the list with `s = σ` on `F` and `F` good for `π`. Let `ν(Δ)` be the smallest length of a scheme. By (2.2), `I(K) <= ν(Δ)`.

## 3. Case 1: d <= 5

If `[d] in Δ` then `K = [-1,1]^d` and `I(K) = 2^d`. This includes `d = 1`. For `2 <= d <= 5` and `[d] not in Δ`, the program `zero_one_unconditional_dim5.py` goes through all complexes on `d` vertices that contain all `{v}` and are not the full simplex, up to permutations of the vertices (1, 4, 19 and 179 complexes for `d = 2, 3, 4, 5`). For each it produces a map `s -> π^s` and verifies from the definition that the `2^d` pairs `(π^s,s)` form a scheme. So `ν(Δ) <= 2^d`. The enumeration is complete because every antichain is obtained by adding one set at a time, and the program checks that the number of classes of antichains agrees with the known numbers (10, 30, 210 for `d = 3, 4, 5`, including the three antichains `{}`, `{∅}`, `{[d]}`). The search is randomised, but the verification is exact and uses only the definition. ∎

## 4. Case 2: flag complexes, all d

For `a in V` let `Δ-a = {G in Δ : a not in G}` on `V\{a}`, and `lk(a) = {G : a not in G, G ∪ {a} in Δ}`, a complex on `V_a = {v != a : {a,v} in Δ}`.

**(4.1)** *Let `Z = V\(V_a ∪ {a})`. Then `ν(Δ) <= 2ν(lk(a)) + ν(Δ-a)`.*
*Proof.* Facets containing `a`: from each pair `(π,s)` of a shortest scheme of `lk(a)` make two pairs for `Δ`, one for each sign at `a`: the order has `a` at the top, then `V_a` ordered by `π`, then `Z` at the bottom in any order; the signs on `Z` are arbitrary. Let `F` be a facet with `a in F`, and `σ` given. `G = F\{a}` is a facet of `lk(a)`, and `F ∩ Z = ∅`. Take the pair in which `s = σ` on `F` and `G` is good for `π` in `lk(a)`. Then `F` is good for the new order: for `j in Z` the set in (2) is `{j}`; for `j in V_a\G` it is `{i in G : i below j} ∪ {j}`, a face of `lk(a)`, hence of `Δ`.
Facets not containing `a`: these are facets of `Δ-a`. To each pair of a shortest scheme of `Δ-a` add `a` at the bottom with any sign. A facet `F` with `a not in F` that is good before is good after: for `j = a` the set in (2) is `{a}`, and for `j != a` it has not changed. ∎

**(4.2)** *If `Δ` is flag on `V` (every set all of whose pairs are faces is a face; all `{v} in Δ`), then `ν(Δ) <= 2^{|V|}`.* Induction on `|V|`; for `V = ∅` the only facet is `∅` and `ν = 1`. If all pairs are faces, `Δ` is the full simplex, and all `s` with any order form a scheme. Otherwise choose `a` with `Z != ∅`. Both `lk(a)` and `Δ-a` are flag: for `Δ-a` this is clear; if all pairs of `G ⊆ V_a` are in `lk(a)`, then all pairs of `G ∪ {a}` are in `Δ`, so `G ∪ {a} in Δ`. By induction and (4.1), with `|V_a| <= |V|-2`,
`ν(Δ) <= 2·2^{|V|-2} + 2^{|V|-1} = 2^{|V|}`. ∎

`K` is flag in the sense of the claim iff `Δ` is flag. So `I(K) <= ν(Δ) <= 2^d`. ∎

**Remark.** (4.1) also shows: if `ν(Δ) > 2^{|V|}` for some `Δ`, then for a smallest such `Δ` all pairs of vertices are faces. In that situation no proof for `d >= 6` is known to us.
