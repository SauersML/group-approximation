---
rg: 2
id: nonhyperlinear-hyperbolic-from-random-groups
kind: route
title: "A random group without hyperlinear quotients is a hyperbolic group that is not hyperlinear"
target: nonhyperlinear-hyperbolic-group
requires:
  - random-groups-lose-hyperlinear-shadow-below-half
  - gromov-density-random-groups-hyperbolic-aspherical
---

Take `m = 2` and `d < 1/2` from the first claim. If `d <= 0` or `(2m-1)^(dl) < 1` there were no relators and the group would be free, which is hyperlinear; so `d > 0`. For large odd `l` two events have probability near 1: every homomorphism from the random group `G` to a hyperlinear group is trivial, and `G` is infinite and word-hyperbolic. So some `G` has both properties. If this `G` were hyperlinear, its identity map would be trivial, but `G` is infinite. So `G` is a word-hyperbolic group that is not hyperlinear.

The first claim draws the relators independently, and the second takes a random set of the same size. For `d < 1/2` the probability that two of the independent words agree tends to 0, and without repetition the independent words form a uniformly random set. So the second claim applies to both models.
