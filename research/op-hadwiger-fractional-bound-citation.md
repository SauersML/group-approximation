---
rg: 2
id: op-hadwiger-fractional-bound-citation
kind: route
title: Theorems 1 and 2 of Gorodzha
target: op-hadwiger-fractional-bound
requires: []
---
Source: Y. Gorodzha, *Fractional illumination and the optimal exponential rate in Hadwiger's covering conjecture*, https://arxiv.org/abs/2609.23913 (version 1, 20 September 2026).

**Theorem 1** (quoted). "Every convex body K ⊂ R^d satisfies I*(K) ≤ 2^d. Equality holds if and only if K is a parallelotope, that is, an invertible affine image of [−1,1]^d."

**Theorem 2** (quoted). "As d → ∞, the covering number H(d) satisfies H(d) ≤ 2^d (d log d + d log log d + O(d)), with an absolute implicit constant. In particular, H(d) = 2^{d+O(log d)}."

There `I*` is defined as in the claim, and `H(d)` is the supremum over convex bodies in `R^d` of the least number of smaller positive homothets covering `K`, which equals `sup_K I(K)` by [[op-illumination-equals-covering]].
