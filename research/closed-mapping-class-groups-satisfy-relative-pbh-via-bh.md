---
rg: 2
id: closed-mapping-class-groups-satisfy-relative-pbh-via-bh
kind: route
title: Mapping class groups have solvable word problem, and a faithful actor has trivial kernel
target: closed-mapping-class-groups-satisfy-relative-pbh
requires:
  - countable-decidable-groups-lie-in-b-a
---

`Mod(S_g)` is finitely presented and residually finite, so its word problem is solvable. The same holds for its
subgroups of finite index. By `countable-decidable-groups-lie-in-b-a` it embeds in a group `L` with an action of type
(A) on a set `S`. The action is faithful. `L` is finitely presented, stabilizers are finitely generated, and `L` has
finitely many orbits on two-element subsets. If `S` has at least two elements, it follows that there are finitely many
orbits on `S`, and so on `S × S`. If `S` has one element, this is trivial. So the action is of type `[A_2]` with
trivial kernel, and an embedding in `L` is a sharp embedding in `(L,1)`. ∎
