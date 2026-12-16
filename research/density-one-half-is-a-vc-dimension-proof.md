---
rg: 2
id: density-one-half-is-a-vc-dimension-proof
kind: route
title: Count partitions of a ball for the upper bound and use infinite random groups for the lower bound
target: density-one-half-is-a-vc-dimension
requires:
  - dimension-of-a-target-bounds-its-last-map
---

**Theorem 1, upper bound.** Let `B` be the ball of radius `(l+1)/2` in `F`. It has `n <= 2 q^((l+1)/2)` elements. A reduced word `r` of length `l` is `x y^-1` with `x, y ∈ B`, and `r ∈ N` means `xN = yN`. So `N ∩ S_l` is determined by a partition of `B`, and there are at most `n^n` partitions. A family with VC dimension `v` has at least `2^v` members. So `v_l(Φ) <= n log_2 n = q^((1/2+o(1)) l)`.

**Theorem 1, lower bound.** Let `d < 1/2` and `K = ⌊q^(dl)⌋`. With probability tending to `1` the group `Q` is infinite (Gromov; Ollivier, https://arxiv.org/abs/math/0301187, theorem on random quotients by reduced words, for the free group). Then `⟨⟨r_1, ..., r_K⟩⟩` is a proper normal subgroup, so it lies in `Φ` and contains all `r_j`. By Theorem 1 of the prerequisite with `t = 1` this has probability at most `1/2` if `K >= 16 q log_2(16q) v_l(Φ) + 8q`. So for large `l`

```text
v_l(Φ)  >  (q^(dl) - 1 - 8q) / (16 q log_2(16q)) .
```

This holds for every `d < 1/2`. ∎

**`dim(P) <= 1/2`.** The upper bound holds for every subset of `Φ`.

**Theorem 2.** Let `dim(P) < d' < d`. For infinitely many odd `l` we have `v_l(Φ_P) <= q^(d'l)`. For `K = ⌊q^(dl)⌋` and `t = l`, the condition of Theorem 1 of the prerequisite holds when `l` is large. So for these `l` the group `Q` has no nontrivial map to a group in `P`, with probability at least `1 - 2^-l`. A nontrivial map from `Q` is a nontrivial map from `F` whose kernel contains the `r_j`. And `Q` is infinite and hyperbolic with probability tending
to `1`, by the same theorem, and torsion-free because its presentation complex is aspherical (Ollivier; quoted for this model as Theorem 1.2 in Dahmani, Guirardel and Przytycki, https://arxiv.org/abs/0904.3854). ∎

**Corollary.** A nontrivial finite group has a finite simple quotient. So the kernels of the maps from `F` onto finite simple groups are cofinal among the kernels of maps to finite groups. They are maximal, so every cofinal family contains all of them. A larger family has a larger VC dimension, so `v_l` is the VC dimension of this family. If `dim(finite groups) < 1/2`, Theorem 2 gives the groups. If there are no such groups, then `dim = 1/2`, and since `dim` is a lower
limit, `v_l > q^((1/2-ε) l)` for all large odd `l`.

**The remarks.** By the classification there are at most two finite simple groups of each order, and `F` has at most `h^M` maps to a group of order `h`. So there are at most `2H^(M+1)` kernels of maps onto simple groups of order at most `H`, and their VC dimension is at most `1 + (M+1) log_2 H`. For representations of degree at most `s` in one characteristic the number of traces on `m` words is at most `(m l s^3 + 1)^(M s^2)`; for a shattered set of `m` words this is at least `2^m`, so `m = O(s^2 log(l s))`. That `dim >= 1/6`: below density `1/6` the group `Q` is infinite and residually finite (Ollivier and Wise, *Cubulating random groups at density less than 1/6*, Trans. Amer. Math. Soc. 363 (2011) 4701–4733; Agol, https://arxiv.org/abs/1204.2810), so it has a finite simple quotient, and the argument of the lower bound applies. ∎
