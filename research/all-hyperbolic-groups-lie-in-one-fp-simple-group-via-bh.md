---
rg: 2
id: all-hyperbolic-groups-lie-in-one-fp-simple-group-via-bh
kind: route
title: Hyperbolic groups form a listable class with a uniform word problem
target: all-hyperbolic-groups-lie-in-one-fp-simple-group
requires:
  - common-decidable-hosts-iff-uniform-word-problem
  - boone-higman-conjecture
---

The finite presentations of hyperbolic groups form a computably enumerable class (Papasoglu), and the word problem is
uniformly solvable on it, by Dehn's algorithm with the constant found in the search. So part 3 of
`common-decidable-hosts-iff-uniform-word-problem` applies, with `boone-higman-conjecture` as its hypothesis. It gives
one finitely presented simple group that contains every hyperbolic group. ∎
