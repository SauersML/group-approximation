# 1-unconditional bodies with extreme points in {-1,0,1}^d: what is missing for d >= 8

**Update, 2026-12-16.** `ν(Δ) <= 2^d` is now proved for `d = 6` and for several classes in all dimensions, by another method that does not use `M(a)`: [[op-hadwiger-zero-one-largest-facet]].
The *fractional* form of the inequality below is also proved, for every `Δ` that is not the full simplex and every vertex `a` outside some largest facet `N`. Put `n = d-1`, `V = [d]\{a}`, `R = V\N`; choose `S ⊆ R` uniformly at random and put
`R\S` at the bottom, then `N`, then `S`. A face `G` of `lk(a)` is good if `S = G\N`, which has probability `2^{-|R|}`. As `G ∪ {a}` is a face, `|G| <= |N|-1`, so `2^{-|R|} = 2^{-(n-|N|)} >= 2·2^{-(n-|G|)}`. With independent uniform signs and total weight
`2^{n-1} = 2^{d-2}`, each pair (face, sign pattern) gets weight at least `1`. ∎
So the random tests described below are no longer needed as evidence for the fractional form. The integral inequality `M(a) <= 2^{d-2}` is still open. `ν(Δ) <= 2^d` is also proved if some facet has at least `d-2` elements ([[op-hadwiger-zero-one-codim-two]]); this includes the example at the end of this note, so the vertex Turán density of the hypercube is no obstruction there.
The case `d = 7` is now proved too: [[op-hadwiger-zero-one-dim-seven]]. The fractional inequality, with its proof, is part 2 of [[op-hadwiger-zero-one-all-dims]], where the general case is discussed. The smallest open dimension is `d = 8`.

The rest of this note is the version of 2026-12-15.

Status: 2026-12-15. Nothing in this note is a proved result unless it says so. Notation is that of
[[op-hadwiger-zero-one-unconditional-proof]]: `Δ` is a simplicial complex on `[d]`, "good" is condition (2) there, and `ν(Δ)` is the
least length of a scheme. The aim is `ν(Δ) <= 2^d` for every `Δ`.

**Reduction (proved, same argument as (4.1) there).** For a vertex `a` let `M(a)` be the least number of pairs (order, signs) on `[d]\{a}`
such that each face `G` of `lk(a)`, with each sign pattern on `G`, has a pair that extends the pattern and for which `G` is good in `Δ-a`.
Putting `a` at the top for facets containing `a` and at the bottom for the others gives

`ν(Δ) <= 2 M(a) + ν(Δ-a)`.

So by induction it is enough to find, for each `Δ` that is not a cone, a vertex `a` with `M(a) <= 2^{d-2}`. This holds if `a` has a non-neighbour,
and also if some facet is `[d]\{a}` (then all orders are good, and the sign vectors on `[d]\{a}` with product `+1` suffice).

**Missing step.** The inequality `M(a) <= 2^{d-2}` for a suitable `a` when all pairs are faces.

**Evidence.** For the fractional version of `M(a)`, the vertex contained in the fewest faces satisfied the inequality, up to rounding, in all 48 complexes for
`d = 5` and in 17877 (`d = 6`) and 7689 (`d = 7`) random ones. The value `2^{d-2}` is attained. Choosing `a` in the fewest facets, or in a smallest
non-face, does not always work. Script: `research/artifacts/op-convex/vertex_rule_evidence.py`. This is not a proof, and it does not concern the integral `M(a)`.

**Why counting dimensions is not enough.** Let `F_0` be a facet with `d-2` elements and `a, r` the other two vertices. A natural attempt keeps `F_0`
together and only decides, from the signs, whether `r` goes above or below `F_0`. For faces `G` of `lk(a)` with `r in G` and `|G ∩ F_0| = d-4`, the vertex `r` has to go above,
and the only free signs are those at two elements of `F_0`. If all such `G` occur, the sign vectors with `r` above must meet every 2-dimensional subcube in the directions of `F_0`.
The least density of such a set tends to `1/3` as `d` grows (Kostochka 1976, Johnson–Entringer 1989; see Theorem 1 of Johnson–Talbot,
https://arxiv.org/abs/0904.1479), while a count by dimensions suggests `1/4`. The faces `G` with `|G ∩ F_0| = d-3` and `r not in G` need `r` below and a further `1/4`.
The sum exceeds the available `1/2`. In that example `Δ` contains many more faces, and orders that mix `r` into `F_0` may help. So a proof has to use which faces are present, not only how
large they are.
