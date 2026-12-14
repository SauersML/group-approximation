---
rg: 2
id: two-tapes-rank-mask-shear-example
kind: route
title: "Use shears with a large common input and two output coordinates"
target: two-tapes-rank-mask-shear
requires: []
artifacts:
  - research/artifacts/two-tapes-branches/rank-transport.md
---

All shear maps from k coordinates to r outputs force the nearest fixed flag of the horizontal indicator to be scalar on the active block, with unnormalized squared cost kr/(k+r). Compare r=2 and r=1. The separate Moore-matrix calculation concerns orbit displacements, not the same statistic.
