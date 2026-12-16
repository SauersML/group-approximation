---
rg: 2
id: op-hadwiger-zero-one-unconditional
kind: claim
title: Hadwiger's covering bound holds in R^5 for 1-unconditional bodies whose extreme points have coordinates 0, 1 and -1, and in every R^d for the flag ones
artifacts: [research/artifacts/op-convex/zero_one_unconditional_dim5.py]
---
**Statement.** Let `K ⊂ R^d` be a convex body (compact, convex, nonempty interior) that is invariant under all sign changes of coordinates and whose extreme points all lie in `{-1,0,1}^d`. Then the illumination number satisfies `I(K) <= 2^d` in each of these cases:

1. `d <= 5`;
2. `d` is arbitrary and `K` is *flag*: whenever `F ⊆ {1,...,d}` and `e_i + e_j in K` for all `i != j` in `F`, then `Σ_{i in F} e_i in K`.

By [[op-illumination-equals-covering]], `K` is then covered by `2^d` smaller positive homothets.

These bodies are the convex hulls of unions of coordinate cubes `[-1,1]^F`, `F` a face of a simplicial complex on the vertex set `{1,...,d}` in which every `{i}` is a face.

**Context (checked 2026-12-15).** For general 1-unconditional bodies the bound is known for `d = 3, 4` ([[op-hadwiger-unconditional-dims-3-4]]) and open for `d >= 5`. Sun–Vritsiou, https://arxiv.org/abs/2407.11331 , prove it for `d >= 5` when the projection of `K` to some coordinate hyperplane equals that of its bounding box (Theorem 2), when the same holds for all coordinate subspaces of dimension `d-2` (Proposition 3), and when no extreme point has a zero coordinate (Theorem 5). Case 1 needs none of these conditions; of the 179 complexes that occur for `d = 5`, 150 satisfy neither the first nor the second.

**Later.** [[op-hadwiger-zero-one-largest-facet]] proves the bound for `d <= 6` without a computer, and for some further classes in all dimensions.

**Open here.** The same statement for non-flag bodies of this kind with `d >= 7` in general (some are covered by the theorems just quoted), and the equality case. The proof gives a sufficient condition that is a finite question about each simplicial complex on `d` vertices: `ν(Δ) <= 2^d`, with `ν` defined there. If this condition ever fails, then for a complex with the fewest vertices for which it fails all pairs of vertices are faces. (A failure would not by itself disprove the bound for `K`.)
