---
rg: 2
id: op-hadwiger-zero-one-dim-seven
kind: claim
title: Hadwiger's covering bound 2^d holds up to dimension 7 for sign-symmetric bodies with extreme points in {-1,0,1}^d
---
**Statement.** Let `d <= 7` and let `K ⊂ R^d` be a convex body (compact, convex, nonempty interior) that is invariant under all changes of signs of the coordinates and whose extreme points all lie in `{-1,0,1}^d`. Then the illumination number satisfies `I(K) <= 2^d`. By [[op-illumination-equals-covering]], `K` is covered by `2^d` smaller positive homothets.

**What was known (checked 2026-12-16).** For `d <= 6` this is [[op-hadwiger-zero-one-largest-facet]]; for `d = 3, 4` it is contained in a theorem of Sun–Vritsiou ([[op-hadwiger-unconditional-dims-3-4]]). For `d = 7` it follows from [[op-hadwiger-zero-one-codim-two]] and [[op-hadwiger-zero-one-largest-facet]] unless the largest number of nonzero coordinates of an extreme point is four. No earlier result was found for `d = 7` in general.

**Not covered.** The equality case, and `d >= 8` in general (see [[op-hadwiger-zero-one-all-dims]] for what is proved in all dimensions).
