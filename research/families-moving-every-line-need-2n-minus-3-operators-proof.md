---
rg: 2
id: families-moving-every-line-need-2n-minus-3-operators-proof
kind: route
title: "The family maps a trivial bundle onto the tangent bundle of projective space, and the kernel has a Stiefel-Whitney class of high degree"
target: families-moving-every-line-need-2n-minus-3-operators
requires: []
---

Let `P = RP^(n-1)` and let `xi` be the tautological line bundle on it. An operator `a` gives at each line the linear map `x -> ax mod x`, so a section of `Hom(xi, R^n/xi)`, which is the tangent bundle `TP`. By hypothesis this defines a surjective map from the trivial bundle with fibre `L` onto `TP`. Let `K` be its kernel. Then `TP + K` is trivial, and `rank K = dim L - (n-1)`.

Let `t` be the generator of `H^1(P; Z/2)`, so `t^n = 0`. The total Stiefel-Whitney class of `TP` is `(1+t)^n = (1+t)^(2^k + 1)`. As `(1+t)^(2^(k+1)) = 1` in this ring,

    w(K) = (1+t)^(-(2^k + 1)) = (1+t)^(2^(k+1) - 2^k - 1) = (1+t)^(2^k - 1).

Its part of degree `2^k - 1 = n - 2` is `t^(n-2)`, which is not 0. So `rank K >= n - 2`, and `dim L >= 2n - 3`. QED
