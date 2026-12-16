---
rg: 2
id: pbh-closed-under-finite-edge-graphs-of-groups-via-bh
kind: route
title: Enlarge the vertex groups to actors; then the fundamental group has solvable word problem
target: pbh-closed-under-finite-edge-graphs-of-groups
requires:
  - countable-decidable-groups-lie-in-b-a
  - type-a-action-gives-boone-higman-for-subgroups
  - simple-envelope-forces-solvable-word-problem
---

Each vertex group embeds in a finitely presented group with an action of type (A). Replace it by this group and keep
the finite edge groups. The fundamental group of the old graph of groups embeds in that of the new one (Bass--Serre).
The new vertex groups have solvable word problem, because they embed in finitely presented simple groups
(`type-a-action-gives-boone-higman-for-subgroups`, `simple-envelope-forces-solvable-word-problem`). Membership in a
finite subgroup is then decidable. So normal forms can be computed, and the new fundamental group is finitely
generated with solvable word problem. By `countable-decidable-groups-lie-in-b-a` it lies in `B_A`, and it embeds in a
finitely presented simple group. ∎
