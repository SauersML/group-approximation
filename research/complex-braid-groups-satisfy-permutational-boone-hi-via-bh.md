---
rg: 2
id: complex-braid-groups-satisfy-permutational-boone-hi-via-bh
kind: route
title: Complex braid groups have solvable word problem
target: complex-braid-groups-satisfy-permutational-boone-higman
requires:
  - countable-decidable-groups-lie-in-b-a
  - complex-braid-groups-in-pbh-except-g24-g27-g29-g33-g34
  - type-a-action-gives-boone-higman-for-subgroups
  - simple-envelope-forces-solvable-word-problem
---

`W` is a product of irreducible groups `W_i`, and `B(W)` is the product of the groups `B(W_i)`. So it is enough to
solve the word problem in each `B(W_i)`. If `W_i` is not one of the five types `G_24`, `G_27`, `G_29`, `G_33`, `G_34`,
then `B(W_i)` lies in `B_A` by `complex-braid-groups-in-pbh-except-g24-g27-g29-g33-g34`. So it embeds in a finitely
presented simple group (`type-a-action-gives-boone-higman-for-subgroups`), and its word problem is solvable
(`simple-envelope-forces-solvable-word-problem`). For the five types, `B(W_i)` is a Garside group (Bessis,
arXiv:math/0610777), and its word problem is solvable by normal forms (Dehornoy--Paris). By
`countable-decidable-groups-lie-in-b-a` it lies in `B_A`, and it embeds in a finitely presented simple group. ∎
