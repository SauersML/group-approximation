---
rg: 2
id: lot-groups-torsion-free-via-class-s
kind: route
title: A LOT complex becomes contractible after one more 2-cell, so its group is locally indicable
target: lot-groups-are-torsion-free
requires: [b1-zero-2-complexes-map-trivially-into-class-s]
---

Let `Gamma` have `n` vertices, so `n - 1` edges, and let `K` be the presentation complex: one vertex, `n` edges, `n - 1` faces. Attach one more 2-cell to `K` along one generator `v`, and call the result `L`.

- *`L` is simply connected.* Each relator says that the two end vertices of an edge of `Gamma` are conjugate in the group. `Gamma` is connected, so all generators are conjugate to `v`, and `v` is killed.
- *`L` is contractible.* Its Euler characteristic is `1 - n + n = 1`, so `H_2(L; Z)`, which is free, has rank `0`.

So `K` is a connected subcomplex of a contractible 2-complex. By part 2 of the required claim `pi_1(K) = G(Gamma)` is locally indicable: every nontrivial finitely generated subgroup maps onto `Z`. A nontrivial finite cyclic group does not, so there is no torsion.

The first two steps are standard. This also gives local indicability of every LOT group, the other question quoted on the target page. The theorem is that of Bartholdi, Ionin, Kuzminskiy and Mikhailov.
