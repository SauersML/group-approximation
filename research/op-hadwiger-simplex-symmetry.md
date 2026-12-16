---
rg: 2
id: op-hadwiger-simplex-symmetry
kind: claim
title: A convex body in R^d (d at least 3) with all symmetries of a regular simplex is illuminated by 2^d - 1 directions, unless it is a parallelepiped in R^3
---
**Statement.** Let `d >= 3`, `N = d+1`, `V = {v in R^N : Σ v_i = 0}`, and let `K ⊂ V` be a convex body (compact, convex, nonempty interior in `V`) that is invariant under all permutations of the `N` coordinates. Then `I(K) <= 2^d - 1`, unless `d = 3` and `K` is a parallelepiped, in which case `I(K) = 8`.

Here `I(K)` is the illumination number: the least number of nonzero `u in V` such that every `x in ∂K` has some `u` with `x + tu in int K` for some `t > 0`. It equals the least number of smaller positive homothets covering `K` ([[op-illumination-equals-covering]]).

The exceptional case is real: in `R^3` the cube has all symmetries of the regular tetrahedron inscribed in it.

No convexity beyond that of `K`, no smoothness and no central symmetry is assumed. For strictly convex `K` the value is `d+1` (Schramm 1988). For `d = 3` the bound `8` was known, because these bodies are symmetric about a plane (Dekster 2000; Theorem 2.5 in the survey https://arxiv.org/abs/1602.06040). Checked 2026-12-15 and 2026-12-16: no earlier result for this class was found for `d >= 4`, and none for the equality case in `d = 3`.
