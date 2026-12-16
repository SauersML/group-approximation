---
rg: 2
id: nonsofic-kazhdan-torsion-free-tarski-monster-proof
kind: route
title: "A torsion-free monster quotient of a Kazhdan hyperbolic group without sofic quotients"
target: nonsofic-kazhdan-torsion-free-tarski-monster
requires:
  - kazhdan-hyperbolic-group-with-no-sofic-quotient
  - kazhdan-torsion-free-tarski-monster-satisfies-kk
---

Let `Q` be the group of `kazhdan-hyperbolic-group-with-no-sofic-quotient`. It is torsion-free, hyperbolic and nontrivial. It is not elementary, because
a torsion-free elementary group is trivial or infinite cyclic, hence sofic. By `kazhdan-torsion-free-tarski-monster-satisfies-kk`, `Q` has an infinite torsion-free quotient `M` in which every
nontrivial proper subgroup is infinite cyclic. As a quotient of `Q`, the group `M` has property (T), and it is nontrivial, so it is not sofic.
