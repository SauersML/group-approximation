---
rg: 2
id: nonamenable-subgroups-reach-all-places-proof
kind: route
title: "An average over a nonamenable subgroup has norm less than 1, but it has norm 1 on a set with two orbits"
target: nonamenable-subgroups-reach-all-places
requires: []
---

Each nonamenable group contains a finitely generated nonamenable subgroup. Let `S` be a finite symmetric set of generators of such a group `J`, with 1 in `S`, and let `b` be the average over `S`. By Kesten's theorem `|b|_J < 1`. If `J` is a subgroup of `G`, then `|b|_G = |b|_J`, since `l^2(G)` is a multiple of `l^2(J)` as a representation of `J`.

**1.** Take `J` in `K`. As `|b|_{X_n} -> |b|_G < 1`, we have `|b|_{X_n} < 1` for all large `n`. If `K` had two orbits on `X_n`, then so would `J`, at least, and there would be a function with sum 0, not 0, that is constant on the orbits of `J`. It is fixed by `b`, so `|b|_{X_n} = 1`, a contradiction. (`X_n` is not empty for large `n`, since the norm of 1 tends to 1; for the same reason it has at least two points.)

**2.** The norms on `l^2(K)` and `l^2(G)` are equal for elements of `C[K]`, so `K` is heard by the same sets `X_n`. Suppose that all finite quotients of `K` are nilpotent. Let `K'` be the commutator subgroup of `K`. It is not amenable, since `K/K'` is abelian and `K` is not amenable. By 1, used for `K'` in `K`, for large `n` both `K` and `K'` have one orbit on `X_n`, and `X_n` has at least two points. Let `R` be the finite group of permutations of `X_n` that `K` induces, and `T` the stabilizer of a point in `R`. As `T` is not `R`, it lies in a maximal subgroup `U` of `R`. `R` is nilpotent, so `U` is normal and `R/U` has prime order. So the image `R'` of `K'` lies in `U`. But `R'` has one orbit on `X_n`, so `R = R' T`, which lies in `U`. This is a contradiction. QED

**The consequence for free products.** If `G * H` is heard by the sets `X_n`, then `G` and `H` are heard by the same sets, and by 1 each of them has one orbit for large `n`. If `G = F x Z/2`, then `F` has one orbit, and it commutes with the element `t` of order 2. If `t` has a fixed point, it fixes all points. This is impossible for large `n`, since `1 - t` is not 0 on `l^2(G)`. So `t` has no fixed point, and `|X_n|` is even. In the same way it is divisible by 3 for `H = F x Z/3`. QED
