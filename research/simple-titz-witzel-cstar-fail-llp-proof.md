---
rg: 2
id: simple-titz-witzel-cstar-fail-llp-proof
kind: route
title: The groups contain F2 x F2
target: simple-titz-witzel-full-cstar-algebras-fail-llp
requires:
  - simple-titz-witzel-groups-contain-f2-x-f2
  - f2xf2-full-cstar-algebra-fails-llp
---

Each of the five groups contains a subgroup isomorphic to `F_2 x F_2`, by item 4 of `simple-titz-witzel-groups-contain-f2-x-f2`. The groups are finitely presented, hence countable. Apply `f2xf2-full-cstar-algebra-fails-llp`. QED
