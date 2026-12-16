---
rg: 2
id: linear-soficity-depends-on-characteristic-proof
kind: route
title: The compression defect over F_q[N] is an involution that every unitary model kills, while N sofic gives rank models over F_q
target: linear-soficity-depends-on-the-characteristic
requires:
  - sofic-group-with-a-perfect-compression-pair
  - elementary-groups-over-sofic-group-rings-nonsofic
  - char-two-elementary-rank-models-give-unitary-models
  - hyperlinear-infranormal-pair-centralizer-is-normal
---

Let `(N, C)` be the pair of `sofic-group-with-a-perfect-compression-pair`, `R = F_q[N]`, `G = EL_m(R)` and `Gamma = EL_m(F_q[C])`.

**Linear sofic over `F_2`.** By `elementary-groups-over-sofic-group-rings-nonsofic`, item 4, `G` is linear sofic over `F_q`. A choice of basis of `F_q` over `F_2` embeds
`GL_n(F_q)` in `GL_(20n)(F_2)` and preserves the normalized rank of differences. So `G` is linear sofic over `F_2`.

**Not in characteristic zero.** Suppose `G` is linear sofic over a field of characteristic zero. As `m >= 8d`, `char-two-elementary-rank-models-give-unitary-models` gives a
homomorphism `pi` from `G` to the unitary group of a tracial matrix ultraproduct with `pi(g) != 1` for every `g` of order two.

`pi(G)` is a countable subgroup of the unitary group of such an ultraproduct, so it is hyperlinear. `pi(Gamma)` and `pi(G)` have property (T), as quotients of `Gamma` and `G`, and
`pi(Gamma)` is infranormal in `pi(G)`, because the image of a compressor of `Gamma` is a compressor of `pi(Gamma)`. By
`hyperlinear-infranormal-pair-centralizer-is-normal`, the centralizer of `pi(Gamma)` in `pi(G)` is normal.

By item 2 of `elementary-groups-over-sofic-group-rings-nonsofic` and its proof, there are `g in G`, `z in C_G(Gamma)` and `gamma in Gamma` with
`h = [g z g^-1, gamma] = e_12(r)` for some `r != 0` in `R`. As `pi(z)` centralizes `pi(Gamma)`, so does `pi(g z g^-1)`, and `pi(h) = 1`. But `h^2 = e_12(2r) = 1` and `h != 1`, so
`h` has order two and `pi(h) != 1`. This is a contradiction.
