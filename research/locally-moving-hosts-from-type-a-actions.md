---
rg: 2
id: locally-moving-hosts-from-type-a-actions
kind: route
title: A twisted Brin-Thompson group over a type (A) action is simple and contains a copy of V inside every open set
target: decidable-groups-embed-in-fp-locally-moving-groups
requires:
  - permutational-boone-higman-conjecture
  - type-a-action-gives-boone-higman-for-subgroups
---

Let `G` be finitely generated with solvable word problem. By the first premise, a theorem of OpenAI, `G` lies in a group
`L` with an action of type (A) on a set `S`. Let `C` be the Cantor set of infinite binary words. The twisted
Brin--Thompson group `SV_L` of Belk and Zaremsky acts faithfully by homeomorphisms on `X = C^S`. Its elements cut `C^S`
into finitely many bricks and map each brick to another one by a canonical map, which may permute coordinates by an element
of `L`. By the second premise and its source, `SV_L` is finitely presented and simple and contains `L`, hence `G`.

Take both groups of the target equal to `SV_L`. It remains to check condition (top).

- `C^S` is a compact Hausdorff space, and `SV_L` is simple.
- Let `U` be a nonempty open subset. It contains a brick `B`: the set of all points whose coordinates in a finite set of
  places begin with prescribed finite words. The canonical homeomorphism `C^S -> B` puts these words in front. Fix one place
  `s` in `S`. For `v` in Thompson's group `V`, let `v_B` be the map that is the identity outside `B`, and that inside `B`
  acts, through the canonical homeomorphism, as `v` on the coordinate `s` and as the identity on the other coordinates. It
  maps bricks to bricks by canonical maps without permuting coordinates, so it lies in `SV_L`. The map `v -> v_B` is an
  injective homomorphism. So the elements of `SV_L` that fix every point outside `U` contain a copy of `V`, and they do not
  commute.

This is the hand remark on the target's page, written out. It was not possible to use it before, because its hypothesis was
open.
