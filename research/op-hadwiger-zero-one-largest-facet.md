---
rg: 2
id: op-hadwiger-zero-one-largest-facet
kind: claim
title: The covering bound 2^d holds in dimension at most 6 for 1-unconditional bodies with extreme points in {-1,0,1}^d, and in every dimension for those given by binary matroids
---
**Setting.** Let `K ⊂ R^d` be a convex body (compact, convex, nonempty interior) that is invariant under all changes of signs of the coordinates and whose extreme points all lie in `{-1,0,1}^d`. Let `Δ = {F ⊆ [d] : Σ_{i in F} e_i in K}`. This is a simplicial complex containing all `{i}`, and `K` is the convex hull of the cubes `[-1,1]^F`, `F in Δ`. A *facet* is a maximal face. `I(K)` is the illumination number, equal to the least number of smaller positive homothets covering `K` ([[op-illumination-equals-covering]]).

**Statement.** `I(K) <= 2^d` in each of the following cases.

1. `d <= 6`.
2. Every facet of `Δ` has at most three elements (equivalently, every extreme point of `K` has at most three nonzero coordinates); `d` is arbitrary.
3. `Δ` is the complex of independent sets of a matroid without loops that is representable over the field with two elements, for example the complex of forests of a finite graph without loops, with `[d]` the set of edges.
4. There is a facet `N` such that `|N\F| >= 2^{|F\N|} - 1` for every facet `F != N`. This holds in particular if `|F\N| <= 1` for every facet `F`.

Everything follows from one criterion (Theorem A in the proof), except for one complex in case 1 (`d = 6`, all sets with at most four elements), which gets a direct construction. The criterion starts from a facet `N` and asks for certain colourings of the cube `{-1,1}^N`; it can only hold if `N` is a largest facet.

**What was known (checked 2026-12-15 and 2026-12-16).**

* Case 1: for `d = 3, 4` it is part of [[op-hadwiger-unconditional-dims-3-4]]. For `d = 5` it is [[op-hadwiger-zero-one-unconditional]], where the proof used a computer; the proof here uses none.
* Sun–Vritsiou, https://arxiv.org/abs/2407.11331, prove `I(K) <= 2^d - 2` for 1-unconditional bodies that are not parallelepipeds if some facet has `d-1` elements (Theorem 2, `d >= 3`), or if all sets with `d-2` elements are in `Δ` (Proposition 3, `d >= 4`). This contains the part `|N| = d-1` of case 4, the binary matroids of rank `d-1`, and the exceptional complex in case 1.
* Case 2 is easy for `d >= 10`: one direction for each extreme point is enough, and there are at most `8·C(d,3) <= 2^d` of them. So its content is `d = 7, 8, 9`.
* For the other bodies with `d = 6`, and for the rest of cases 2, 3 and 4 with `d >= 7`, the searches found no earlier result.

**Not covered.** The equality case is not treated. For `d >= 7` the bound `2^d` is open for general `Δ`; [[op-hadwiger-zero-one-codim-two]] proves it if some facet has at least `d-2` elements. The criterion of Theorem A alone is not enough: it fails, for every choice of `N`, for the complex of all sets with at most `d-2` elements, `d >= 6` (for which the bound is known, by the Proposition 3 just quoted).
