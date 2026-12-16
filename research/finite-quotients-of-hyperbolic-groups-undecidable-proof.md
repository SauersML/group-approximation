---
rg: 2
id: finite-quotients-of-hyperbolic-groups-undecidable-proof
kind: route
title: "Combine Theorem 9.6 of Bridson and Wilton with a torsion-free hyperbolic group that has no finite quotient"
target: finite-quotients-of-hyperbolic-groups-undecidable
requires:
  - bridson-wilton-hyperbolic-finite-quotient-dichotomy
  - kazhdan-hyperbolic-group-with-no-sofic-quotient
---

The group of `kazhdan-hyperbolic-group-with-no-sofic-quotient` is nontrivial, torsion-free and hyperbolic. It has no nontrivial finite quotient, because finite groups are sofic. A proper subgroup of finite index contains
a proper normal subgroup of finite index, so this group has no proper subgroup of finite index. So statement 1 of `bridson-wilton-hyperbolic-finite-quotient-dichotomy` fails in the torsion-free case, and therefore statement 2 fails
in the torsion-free case. An algorithm for all hyperbolic groups would in particular work for the torsion-free ones, so there is none either.
