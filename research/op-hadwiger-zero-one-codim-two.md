---
rg: 2
id: op-hadwiger-zero-one-codim-two
kind: claim
title: The covering bound 2^d holds for 1-unconditional bodies with extreme points in {-1,0,1}^d that contain a coordinate cube of dimension d-2
---
**Statement.** Let `d >= 3` and let `K ⊂ R^d` be a convex body (compact, convex, nonempty interior) that is invariant under all changes of signs of the coordinates and whose extreme points all lie in `{-1,0,1}^d`. Suppose that for some two indices `a != b` the point `Σ_{i != a,b} e_i` is in `K`; in other words, `K` contains the cube `[-1,1]^{d-2}` in the coordinate subspace `x_a = x_b = 0`. Then the illumination number satisfies `I(K) <= 2^d`. By [[op-illumination-equals-covering]], `K` is covered by `2^d` smaller positive homothets.

**What was known (checked 2026-12-16).** Sun–Vritsiou, https://arxiv.org/abs/2407.11331, prove `I(K) <= 2^d - 2` for 1-unconditional bodies that are not parallelepipeds and have all `e_i` on the boundary, without a condition on the other extreme points, if `K` contains one such cube of dimension `d-1` (Theorem 2, `d >= 3`) or all such cubes of dimension `d-2` (Proposition 3, `d >= 4`). Here one cube of dimension `d-2` is enough, but the extreme points must be in `{-1,0,1}^d`. For `d = 3, 4` the bound is contained in Theorem 1 of the same paper ([[op-hadwiger-unconditional-dims-3-4]]), and for `d <= 6` in [[op-hadwiger-zero-one-largest-facet]]; so the content here is `d >= 7`. No earlier result of this form was found.

**Use.** This is one step in the proof for `d = 7`: [[op-hadwiger-zero-one-dim-seven]]. There are two proofs here; the shorter one is [[op-hadwiger-zero-one-codim-two-short-proof]].

**Not covered.** The equality case; bodies of this kind in general for `d >= 8`; 1-unconditional bodies with other extreme points.
