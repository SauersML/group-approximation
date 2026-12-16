---
rg: 2
id: op-illumination-equals-covering
kind: claim
title: The least number of smaller positive homothets covering a convex body equals its illumination number
---
**Statement.** Let `K` be a convex body in `R^d`, `d >= 1` (compact, convex, nonempty interior). A nonzero vector `u` *illuminates* `x in ∂K` if `x + tu in int K` for some `t > 0`. Let `I(K)` be the least number of nonzero vectors such that each `x in ∂K` is illuminated by one of them, and `c(K)` the least `m` such that `K ⊆ ∪_{i=1}^m (t_i + λ_i K)` with `t_i in R^d`, `0 < λ_i < 1`. Then `I(K) = c(K)`.

This is classical (Hadwiger, Boltyanski, Gohberg–Markus; see Bezdek–Khan, https://arxiv.org/abs/1602.06040, Section 1). A short proof is recorded so that the other nodes can use either language.
