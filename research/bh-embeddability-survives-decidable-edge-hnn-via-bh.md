---
rg: 2
id: bh-embeddability-survives-decidable-edge-hnn-via-bh
kind: route
title: Such an HNN extension has solvable word problem
target: bh-embeddability-survives-decidable-edge-hnn
requires:
  - countable-decidable-groups-lie-in-b-a
  - simple-envelope-forces-solvable-word-problem
---

`A` is finitely generated and embeds in a finitely presented simple group, so its word problem is solvable
(`simple-envelope-forces-solvable-word-problem`). Membership in `C_1` and `C_2` is decidable, and `phi` and its
inverse are computable. So by Britton's lemma the word problem of `A*_phi` is solvable. It is finitely generated. By
`countable-decidable-groups-lie-in-b-a` it embeds in a finitely presented simple group. ∎
