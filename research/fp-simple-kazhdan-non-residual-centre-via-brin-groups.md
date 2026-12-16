---
rg: 2
id: fp-simple-kazhdan-non-residual-centre-via-brin-groups
kind: route
title: "A Brin group of large dimension is such a finitely presented simple group"
target: fp-simple-group-with-kazhdan-subgroup-of-non-residual-centre
requires:
  - kazhdan-infinite-center-subgroups-of-brin-groups
  - brin-groups-nv-are-fp-and-simple
---

Take `S = NV` with `N` large. It is finitely presented and simple (`brin-groups-nv-are-fp-and-simple`). By `kazhdan-infinite-center-subgroups-of-brin-groups` it contains a subgroup `K`
with property (T), infinite cyclic center and no nontrivial finite quotient. `K` is finitely generated, because it is a discrete group with property (T). A proper subgroup of finite index would
contain a proper normal subgroup of finite index, so `K` has no proper subgroup of finite index, and its finite residual is `K`. So the center of `K` meets the finite residual in an infinite group.
