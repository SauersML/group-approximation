---
rg: 2
id: weakly-branch-groups-zero-rank-gradient-proof
kind: route
title: The boundary action of a weakly branch group is micro-supported, so its profinite actions have cost one
target: weakly-branch-groups-have-zero-rank-gradient
requires:
  - micro-supported-groups-have-fixed-price-one
  - fpbs-abert-nikolov-rank-gradient-equals-profinite-cost
---

`X = ∂T` is a nonempty compact Hausdorff space, and the cones `∂T_v` form a basis of its topology. `G` acts faithfully
on `X`, because every vertex lies on a ray from the root, so an automorphism fixing all rays fixes all vertices. For a
nonempty open `U` choose `∂T_v ⊆ U`. Then `1 ≠ Rist_G(v) ≤ G_U`, since an element of `Rist_G(v)` fixes every vertex
outside `T_v` and so every end outside `∂T_v`. By `micro-supported-groups-have-fixed-price-one`, `G` has fixed price
one. In particular `G` is infinite.

Let `(G_n)` be as in the statement. Translation of `G` on `lim G/G_n` with Haar measure is p.m.p., and it is free since
the intersection of the `G_n` is trivial. The space is standard and nonatomic because `G` is infinite and residually
finite along the chain. So the action has cost `1`, and
`fpbs-abert-nikolov-rank-gradient-equals-profinite-cost` gives rank gradient `1 - 1 = 0`.

The level stabilizers `St_G(n)` are normal, have finite index because `T` is locally finite, decrease, and meet in `1`.
So they are one such chain. ∎
