---
rg: 2
id: hyperlinear-infranormal-pair-centralizer-is-normal-proof
kind: route
title: "Read the centralizer inside a faithful tracial model"
target: hyperlinear-infranormal-pair-centralizer-is-normal
requires:
  - kazhdan-compression-pairs-normalize-all-tracial-models
---

`G` has property (T), so it is finitely generated, and finitely many elements `t_1,...,t_s` with `t_i H t_i^-1 <= H` already generate it. Since `G` is hyperlinear there is an injective
homomorphism `f` from `G` to the unitary group of a tracial matrix ultraproduct `M`. By `kazhdan-compression-pairs-normalize-all-tracial-models`, `f(G)` normalizes
the commutant `f(H)' cap M`. As `f` is injective, `C_G(H)` is the preimage of this commutant under `f`, so it is normal in `G`.
