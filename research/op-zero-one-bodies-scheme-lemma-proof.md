---
rg: 2
id: op-zero-one-bodies-scheme-lemma-proof
kind: route
title: Weights 1,2,4,... along a good order illuminate, and the Sauer-Shelah-Pajor lemma gives the bijections
target: op-zero-one-bodies-scheme-lemma
requires: []
---
**The setting.** `K` is closed under decreasing absolute values of coordinates, since the result of such a change is in the convex hull of the sign changes of the point. So `Δ` is a simplicial complex. As `K` has interior points, some extreme point has a nonzero `i`-th coordinate, so `{i} in Δ`. An extreme point has entries `±1` on its support `F in Δ`, and `F` is a facet: if `F ∪ {j} in Δ`, `j not in F`, the point is the midpoint of two other points of `K`. So every extreme point has the form

`x = Σ_{i in F} σ_ie_i`, `F` a facet, `σ in {±1}^F`. (1)

Conversely, let `F` be a facet and write `1_F` as a convex combination of extreme points with positive coefficients. Each of them has all coordinates in `F` equal to `1`, so its support contains `F`, hence is `F`, and it equals `1_F`. So `1_F` is an extreme point.

For a complex `Δ'` containing all `{i}` let `K'` be the convex hull of the cubes `[-1,1]^F`, `F in Δ'`. If `1_G in K'`, write `1_G` as a convex combination of points `x_k` of these cubes with positive coefficients. Each `x_k` has all coordinates in `G` equal to `1`, so `G` is contained in a face of `Δ'`. So the complex of `K'` is `Δ'`.

**Part 1.** For `x in ∂K` let `N(x)` be the set of nonzero `n` with `n·z <= n·x` for all `z in K`. A direction `u` illuminates `x` iff `u·n < 0` for all `n in N(x)` (if no point `x+tu`, `t > 0`, is in the interior of `K`, separate the ray from the interior). If `x` is a convex combination with positive coefficients of extreme points `x_k`, then `N(x) ⊆ N(x_k)`. So a set of directions that illuminates all points (1) illuminates `∂K`. It remains to show:

*Let `F` be a facet that is good for `π`, `x` as in (1), and let `s in {±1}^V` with `s = σ` on `F`. Let `w_i = 2^{p(i)}`, `p(i)` the position of `i` in `π` counted from the lowest. Then `-y`, `y = (s_iw_i)_i`, illuminates `x`.*

Let `n in N(x)`. By symmetry assume `σ_i = 1` on `F`. Changing the sign of the `i`-th coordinate of `x` gives a point of `K`, so `n_i >= 0` for `i in F`. For `j not in F` let `L = {i in F : i below j}`. As `F` is good, `1_L ± e_j in K`, so `Σ_{i in L} n_i + |n_j| <= Σ_{i in F} n_i`, that is `|n_j| <= Σ_{i in F, i above j} n_i`. Hence `y·n >= Σ_{i in F} n_i (w_i - Σ_{j not in F, j below i} w_j)`. Each bracket is positive, because `w_i` is larger than the sum of the weights at all lower positions. So `y·n >= 0`, and `y·n = 0` only if `n_i = 0` on `F`, and then `n_j = 0` off `F` too, which is impossible. ∎

**Part 2.** Let `F\N = S` and `j in V\F`. If `j in N`, the elements of `F` below `j` are in `N`, so the set `{i in F : i below j} ∪ {j}` is a subset of `N in Δ`. If `j in R`, then `j in R\S` is in the lowest block, which contains no element of `F`, so the set is `{j}`. ∎

**Lemma.** *Let `R` be a finite set, and for each `Y ⊆ R` let `h_Y in {0,1}^Y` be given. Then there is a bijection `q` from the set of subsets of `R` to `{0,1}^R` with `q(Y) = h_Y` on `Y` for every `Y`.*
*Proof.* Let `C_Y = {ρ in {0,1}^R : ρ = h_Y on Y}`. Both sets have `2^{|R|}` elements, so by Hall's theorem it is enough that `|∪_{Y in 𝒴} C_Y| >= |𝒴|` for each family `𝒴` of subsets of `R`. Let `A` be the complement of this union. For `Y in 𝒴` no element of `A` restricts to `h_Y` on `Y`, so `A` does not shatter `Y` (a set `Y` is shattered by `A` if all elements of `{0,1}^Y` are restrictions of elements of `A`). By the Sauer–Shelah lemma in Pajor's form, `A` shatters at least `|A|` subsets of `R`. So `|A| <= 2^{|R|} - |𝒴|`. ∎

(Pajor's form, by induction on `|R|`: if `|A| <= 1` it is clear, as a nonempty `A` shatters `∅`. Otherwise choose `r` on which two elements of `A` differ, and let `A_1`, `A_0` be the parts with `ρ_r = 1`, `ρ_r = 0`, restricted to `R\{r}`. They shatter at least `|A_1|` and `|A_0|` subsets of `R\{r}`. If a set `Y` is shattered by one of them, `A` shatters it; if by both, `A` shatters `Y` and `Y ∪ {r}`.)

**Part 3.** Let `g_∅` be the only map to `{0,1}^∅`. For each `z` let `q_z` be the bijection of the Lemma for `h_Y = g_Y(z)`. Let `F` be a facet as in the statement, `σ in {0,1}^F`, `Y = F\N`. By (c) there is `z` with `z = σ` on `F ∩ N` and `g_Y(z) = σ` on `Y`. (If `Y = ∅`, then `F = N`; take `z = σ`.) Let `ρ = q_z(Y)` and `s = (z,ρ)`. Then `ρ = g_Y(z) = σ` on `Y`, so `s = σ` on `F`, and `q_z^{-1}(ρ) = Y`. By part 2, `F` is good for the order attached to `s`. ∎

**Part 4.** On `{z' : z' = z on F ∩ N}` the linear map takes the values `c + Σ_{i in N\F} z'_iφ_i` with a constant `c` and free `z'_i in F_2`; these are all elements of `F_2^Y`. If `k = 1`, then `F != N`, so `N\F` is nonempty and `φ_i = 1` spans. In the last case let `g_Y(z)` be the number of `i in N` with `z_i = 1`, modulo `2^k`, with the residues identified with `{0,1}^Y` by any bijection. On `{z' : z' = z on F ∩ N}` this number takes at least `2^k` consecutive values. ∎
