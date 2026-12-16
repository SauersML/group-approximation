---
rg: 2
id: op-hadwiger-zero-one-largest-facet-proof
kind: route
title: Sort the other coordinates above or below a largest facet; the Sauer-Shelah-Pajor lemma gives the matching and linear maps over F_2 give the colourings
target: op-hadwiger-zero-one-largest-facet
requires: []
---
Notation: `V = [d]`, `Δ` as in the claim, `1_F = Σ_{i in F} e_i`. `{±1}^F` is the set of sign vectors on `F`; `{±1}^∅` has one element.

## 1. Good orders and schemes

(This section repeats, with proofs, what is needed from [[op-hadwiger-zero-one-unconditional-proof]].)

`K` is closed under decreasing absolute values of coordinates, since the result of such a change is in the convex hull of the sign changes of the point. So `Δ` is a simplicial complex. All `{i} in Δ`, because `K` has interior points, so some extreme point has a nonzero `i`-th coordinate. An extreme point has entries `±1` on its support `F in Δ`. If `F` is not a facet, say `F ∪ {j} in Δ`, the point is the midpoint of two other points of `K`. So every extreme point is of the form

`x = Σ_{i in F} σ_ie_i`, `F` a facet of `Δ`, `σ in {±1}^F`. (1)

For `x in ∂K` let `N(x)` be the set of nonzero `n` with `n·z <= n·x` for all `z in K`. The direction `u` illuminates `x` iff `u·n < 0` for all `n in N(x)`. If `x` is a convex combination with positive coefficients of extreme points `x_k`, then `N(x) ⊆ N(x_k)`. So a set of directions that illuminates all points (1) illuminates `∂K`.

Let `π` be a linear order on `V`. A facet `F` is **good for `π`** if for every `j in V\F`

`{i in F : i below j} ∪ {j} in Δ`. (2)

**Lemma 1.** *Let `F` be good for `π`, `x` as in (1), and `s in {±1}^V` with `s = σ` on `F`. Let `w_i = 2^{p(i)}`, `p(i)` the position of `i` in `π` counted from the lowest. Then `-y`, `y = (s_iw_i)_i`, illuminates `x`.*
*Proof.* Let `n in N(x)`. By symmetry assume `σ_i = 1` on `F`. Changing the sign of the `i`-th coordinate of `x` gives a point of `K`, so `n_i >= 0` for `i in F`. For `j not in F` put `L = {i in F : i below j}`. By (2), `1_L ± e_j in K`, so `Σ_{i in L} n_i + |n_j| <= Σ_{i in F} n_i`, that is `|n_j| <= Σ_{i in F, i above j} n_i`. Hence `y·n >= Σ_{i in F} n_i (w_i - Σ_{j not in F, j below i} w_j)`. Each bracket is positive, because `w_i` is larger than the sum of the weights at all lower positions. So `y·n >= 0`, and `y·n = 0` only if `n_i = 0` on `F`, and then `n_j = 0` off `F` too, which is impossible. ∎

A **scheme** is a list of pairs `(π,s)` such that for each facet `F` and each `σ in {±1}^F` some pair in the list has `s = σ` on `F` and `F` good for `π`. By Lemma 1, `I(K)` is at most the length of any scheme.

## 2. The criterion

Fix a facet `N` of `Δ` and let `R = V\N`. For a facet `F != N` both `F\N` and `N\F` are nonempty.

**Theorem A.** *Suppose that for each nonempty `Y ⊆ R` there is a map `g_Y : {±1}^N -> {±1}^Y` with this property: for each facet `F` with `F\N = Y`, and each `z in {±1}^N`, `g_Y` maps the set `{z' : z' = z on N ∩ F}` onto `{±1}^Y`. Then there is a scheme of length `2^d`, so `I(K) <= 2^d`.*

(For a `Y` that is not of the form `F\N` there is no condition.)

**Lemma 2.** *Let `R` be a finite set, and for each `Y ⊆ R` let `h_Y in {±1}^Y` be given. Then there is a bijection `q` from the set of subsets of `R` to `{±1}^R` with `q(Y) = h_Y` on `Y` for every `Y`.*
*Proof.* Let `C_Y = {ρ in {±1}^R : ρ = h_Y on Y}`. Both sets have `2^{|R|}` elements, so by Hall's theorem it is enough that `|∪_{Y in 𝒴} C_Y| >= |𝒴|` for each family `𝒴` of subsets of `R`. Let `A` be the complement of this union in `{±1}^R`. For `Y in 𝒴` no element of `A` restricts to `h_Y` on `Y`, so `A` does not shatter `Y` (a set `Y` is shattered by `A` if all elements of `{±1}^Y` are restrictions of elements of `A`). By the Sauer–Shelah lemma in Pajor's form, a set `A ⊆ {±1}^R` shatters at least `|A|` subsets of `R`. So `|A| <= 2^{|R|} - |𝒴|`. ∎

(Pajor's form, by induction on `|R|`: if `|A| <= 1` it is clear, as a nonempty `A` shatters `∅`. Otherwise choose `r` on which two elements of `A` differ, and let `A_+`, `A_-` be the parts with `ρ_r = 1`, `ρ_r = -1`, restricted to `R\{r}`. They shatter at least `|A_+|` and `|A_-|` subsets of `R\{r}`. If a set `Y` is shattered by one of them, `A` shatters it; if by both, `A` shatters `Y` and `Y ∪ {r}`.)

*Proof of Theorem A.* Let `g_∅` be the only map to `{±1}^∅`. For each `z in {±1}^N` let `q_z` be the bijection of Lemma 2 for `h_Y = g_Y(z)`. Write `s in {±1}^V` as `s = (z,ρ)` with `z in {±1}^N`, `ρ in {±1}^R`, and let `S(s) = q_z^{-1}(ρ) ⊆ R`. Let `π^s` be an order with the elements of `R\S(s)` at the bottom, then `N`, then `S(s)` at the top; inside the three blocks the order is arbitrary. The pairs `(π^s,s)` are `2^d` in number. They form a scheme:

Let `F` be a facet, `σ in {±1}^F`, `Y = F\N`. By assumption there is `z in {±1}^N` with `z = σ` on `N ∩ F` and `g_Y(z) = σ` on `Y`. (If `Y = ∅` then `F = N`; take `z = σ`.) Let `ρ = q_z(Y)` and `s = (z,ρ)`. Then `ρ = g_Y(z) = σ` on `Y`, so `s = σ` on `F`. Also `S(s) = Y`. The facet `F` is good for `π^s`: let `j not in F`. If `j in N`, the elements of `F` below `j` are in `N`, since `F\N = Y` is at the top; so the set in (2) is a subset of `N`. If `j in R`, then `j in R\Y` is in the bottom block, which contains no element of `F`; so the set in (2) is `{j}`. ∎

**Linear maps.** Identify `{±1}` with the field `F_2`. Suppose vectors `φ_i in F_2^Y` (`i in N`) are given such that for every facet `F` with `F\N = Y` the vectors `φ_i`, `i in N\F`, span `F_2^Y`. Then `g_Y(z) = Σ_{i in N} z_iφ_i` has the property in Theorem A: on `{z' : z' = z on N ∩ F}` it takes the values `c + Σ_{i in N\F} z'_iφ_i`, which is all of `F_2^Y`. (3)

If `|Y| = 1`, the vectors `φ_i = 1` for all `i` always work, as `N\F` is nonempty. (4)

If `N` is a facet with the largest number of elements, then `|N\F| = |N| - |F| + |F\N| >= |F\N|` for every facet `F`. (5)

## 3. Cases 4, 3 and 2

**Case 4.** Let `k = |Y|`, and let `g_Y(z)` be the number of `i in N` with `z_i = 1`, modulo `2^k`, with the residues identified with `{±1}^Y` by any bijection. If `|N\F| >= 2^k - 1`, then on `{z' : z' = z on N ∩ F}` this number takes at least `2^k` consecutive values, so every residue. Theorem A applies. If `|F\N| = 1`, the condition `|N\F| >= 1` holds. ∎

**Case 3.** The facets are the bases. Let `N` be a basis, and represent the matroid by vectors `v_j` (`j in V`) over `F_2`, with `(v_i)_{i in N}` a basis of their span. Write `v_y = Σ_{i in N} a_{iy}v_i` for `y in R`. For `Y ⊆ R` let `φ_i = (a_{iy})_{y in Y}`. Let `F` be a basis with `F\N = Y` and `D = N\F`; then `|D| = |Y|`. Modulo the span of `v_i`, `i in N ∩ F`, the vectors `v_y`, `y in Y`, are a basis of the quotient, which has the basis `v_i`, `i in D`. So the square matrix `(a_{iy})_{i in D, y in Y}` is invertible, and its rows `φ_i`, `i in D`, span `F_2^Y`. By (3), Theorem A applies. (Forests of a graph are the independent sets of its cycle matroid, which is representable over `F_2`.) ∎

**Case 2.** The two forms of the condition agree: by (1) the support of an extreme point is a facet, and for a facet `F` the point `1_F` is extreme. (If `1_F` is a convex combination of extreme points with positive coefficients, each of them has all coordinates in `F` equal to `1`, so its support contains `F`, hence is `F`, and it equals `1_F`.) Let `N` be a largest facet, `m = |N| <= 3`, and `Y = F\N` with `k = |Y| >= 1`. By (5), `|N\F| >= k`; and `k <= |F| <= m`. For `k = 1` use (4). For `k = m`, `N\F = N`; let the `φ_i` be a basis of `F_2^Y`. There remains `m = 3`, `k = 2`: let the three `φ_i` be the three nonzero vectors of `F_2^2`; any two of them span. By (3), Theorem A applies. ∎

## 4. Case 1: d <= 6

If `V in Δ`, then `K = [-1,1]^d` and `I(K) = 2^d`. Otherwise let `m <= d-1` be the largest size of a facet. If `m = d-1`, take `N` with `|N| = d-1`; then `|R| = 1` and (4) is enough. If `m <= 3`, this is case 2. For `d <= 5` nothing else is possible. For `d = 6` there remains `m = 4`.

Let `N` be a facet with four elements, `R = {r,r'}`. For `|Y| = 1` use (4). Let `Y = R`. By (5), `|N\F| >= 2` for the facets `F ⊇ R`.

*Suppose there are `i != j` in `N` with `R ∪ (N\{i,j}) not in Δ`.* Let `φ_i = φ_j` be one nonzero vector of `F_2^2`, and let the `φ` of the other two elements of `N` be the other two nonzero vectors. Let `F ⊇ R` be a facet. Then `N\F` has at least two elements and is not `{i,j}`, so it contains two elements with different `φ`, and these span `F_2^2`. By (3), Theorem A applies.

*Otherwise*, for the facet `N` considered, all sets `F` with `|F| = 4` and `F ⊇ V\N` are in `Δ`. We may assume that this is so for every facet `N` with four elements. In terms of the complements, which are pairs: if the complement of a 4-element face is `e`, then every pair disjoint from `e` is the complement of a 4-element face. Any two pairs in a 6-element set are joined by a chain of pairs in which neighbours are disjoint (`{1,2}` and `{1,3}` are both disjoint from `{4,5}`). So every 4-element set is a face, and `Δ` consists of all sets with at most four elements, as `m = 4`.

For this `Δ` we give a scheme directly. Write `s in {±1}^6` with `0,1` in place of `-1,1`, and let `t(s) in {1,2,3}` depend on `(s_1,s_2,s_3)` as follows:

`T_1 = {111, 001}`, `T_2 = {100, 010, 011}`, `T_3 = {000, 110, 101}`, and `t(s) = i` if `(s_1,s_2,s_3) in T_i`.

These three sets partition `{0,1}^3`. Let `π^s` be any order with `t(s)` at the top. A facet `F` (four elements) with `t(s) in F` is good for `π^s`: for `j not in F` the set in (2) has at most `3+1` elements. So we need, for each pair `{i,j} = V\F` and each choice of the coordinates of `s` outside `{i,j}`, a choice of `s_i, s_j` with `t(s) not in {i,j}`.
 - `i, j >= 4`: always true.
 - `i <= 3 < j`: no two elements of `T_i` differ exactly in the `i`-th coordinate. (`T_1`: `111`, `001` differ in two places. `T_2`: only `010` and `011` differ in one place, the third. `T_3`: any two differ in two places.) So one of the two values of `s_i` gives `t(s) != i`.
 - `i, j <= 3`, `k` the third element: `T_k` contains elements with `k`-th coordinate `0` and with `k`-th coordinate `1` (`T_1`: `001`, `111`; `T_2`: `100`, `010`; `T_3`: `000`, `101`). So `s_i,s_j` can be chosen with `t(s) = k`.
The `2^6` pairs `(π^s,s)` form a scheme. ∎

## 5. Remarks

**The fractional version holds for all `Δ`.** Let `N` be a largest facet. Choose `S ⊆ R` and `s in {±1}^V` uniformly and independently at random, and order `V` as in the proof of Theorem A. Let `x` be a point (1). If `S = F\N` then `F` is good, and if also `s = σ` on `F`, the direction of Lemma 1 illuminates `x`. This has probability `2^{-|R|-|F|} >= 2^{-d}`, because `|F| <= |N|`. So the random direction, taken with total weight `2^d`, illuminates each `x` with weight at least `1`. (For the illumination number itself this fractional bound is not new: for centrally symmetric bodies it is due to Naszódi; for all convex bodies see [[op-hadwiger-fractional-bound]], whose source is a preprint.)

**Where the criterion stops.** The hypothesis of Theorem A gives `2^{|N\F|} >= 2^{|F\N|}`, so `|F| <= |N|` for every facet `F`: only a largest facet can serve as `N`. Suppose that `|Y| = 2` and that `N` contains four elements such that each of their six pairs is `N\F` for some facet `F` with `F\N = Y`. Then there is no map `g_Y`. Indeed, fix the coordinates at the other elements of `N`. On every 2-dimensional face of the remaining cube `{0,1}^4` the map `g_Y` is onto a set with four elements, so it is injective there. Two points of `{0,1}^4` at distance at most `2` lie in a common 2-dimensional face, so they have different values. Three points cannot have pairwise distances at least `3`, because the three distances add up to at most `8`. So each of the four values is taken at most twice, but there are 16 points.

This happens for every facet `N` if `Δ` consists of all sets with at most `d-2` elements, `d >= 6`. The scheme given for this complex at the end of section 4 works for every `d >= 3`, with the same table and the same proof. What it uses beyond Theorem A is that a facet `F` can be good for an order of the form of section 2 although the top block is not `F\N`. For `d >= 7` we have no general way to use this.
