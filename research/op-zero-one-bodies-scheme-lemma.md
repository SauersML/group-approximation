---
rg: 2
id: op-zero-one-bodies-scheme-lemma
kind: claim
title: For sign-symmetric bodies with extreme points in {-1,0,1}^d, linear orders attached to sign vectors give illuminating directions, and a facet with suitable colourings gives 2^d of them
---
**Setting.** Let `K ⊂ R^d` be a convex body (compact, convex, nonempty interior), invariant under all changes of signs of the coordinates, with all extreme points in `{-1,0,1}^d`. Put `V = {1,...,d}`, `1_F = Σ_{i in F} e_i`, `Δ = {F ⊆ V : 1_F in K}`. Then `Δ` is a simplicial complex containing all `{i}`. A *facet* is a maximal element of `Δ`; the facets are exactly the supports of the extreme points of `K`. Conversely every simplicial complex on `V` containing all `{i}` comes from such a `K`, the convex hull of the cubes `[-1,1]^F`, `F in Δ`. Sign vectors are written as elements of `{0,1}^V`, with `1` for `+1` and `0` for `-1`.

A facet `F` is **good** for a linear order `π` of `V` if `{i in F : i below j} ∪ {j} in Δ` for every `j in V\F`. A **scheme** is a finite list of pairs `(π,s)`, `π` a linear order of `V` and `s in {0,1}^V`, such that for each facet `F` and each `σ in {0,1}^F` some pair in the list has `s = σ` on `F` and `F` good for `π`. These notions make sense for every simplicial complex that contains all one-element sets.

**Statement.**

1. `I(K)` is at most the length of any scheme for `Δ`. More precisely, the directions `u(π,s) = -((2s_i-1)2^{p(i)})_i`, one for each pair `(π,s)` of the scheme, illuminate `K`, where `p(i)` is the position of `i` in `π`, counted from the lowest. So `u(π,1-s) = -u(π,s)`.
2. *Block orders.* Let `N` be a facet, `R = V\N`, `S ⊆ R`. Let `π` be an order in which all elements of `S` are above all elements of `N`, and these above all elements of `R\S`; inside the blocks it is arbitrary. Then a facet `F` with `F\N = S` is good for `π`.
3. *Colourings.* Let `N` be a facet and `R = V\N`. For each nonempty `Y ⊆ R` let `g_Y : {0,1}^N -> {0,1}^Y` be any map. Then there are bijections `q_z` from the set of subsets of `R` to `{0,1}^R`, one for each `z in {0,1}^N`, with the following property. For `s = (z,ρ)`, `z in {0,1}^N`, `ρ in {0,1}^R`, take `s` with any block order as in 2 with `S = q_z^{-1}(ρ)`; the orders inside the blocks may depend on `s` in any way. Let `F` be a facet such that `F = N`, or such that for `Y = F\N` and each `z in {0,1}^N`

   (c) `g_Y` takes all values in `{0,1}^Y` on `{z' : z' = z on F ∩ N}`.

   Then `F` is *served* by these `2^d` pairs: for each `σ in {0,1}^F` one of them has `s = σ` on `F` and `F` good. In particular, if (c) holds for all facets `F != N`, the `2^d` pairs form a scheme.
4. *Examples.* Condition (c) holds for all facets `F` with `F\N = Y`, `|Y| = k`, if `g_Y(z) = Σ_{i in N} z_iφ_i` with vectors `φ_i in F_2^Y` such that `{φ_i : i in N\F}` spans `F_2^Y` for each facet `F` with `F\N = Y`; for `k = 1` one can always take all `φ_i = 1`. It also holds if `|N\F| >= 2^k - 1` for each such `F`.

This collects what is used in [[op-hadwiger-zero-one-largest-facet]], [[op-hadwiger-zero-one-all-dims]], [[op-hadwiger-zero-one-dim-seven]] and [[op-hadwiger-zero-one-codim-two]].
