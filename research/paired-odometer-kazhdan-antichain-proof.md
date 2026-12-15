---
rg: 2
id: paired-odometer-kazhdan-antichain-proof
kind: route
title: "Index expensive levels by the finite prefixes of an infinite message"
target: paired-odometer-kazhdan-antichain
requires: ["paired-corridor-common-odometer", "paired-subshift-lef-almost-inclusion", "paired-subshift-matrix-obstruction", "simple-kazhdan-lef-group-from-minimal-subshift"]
artifacts:
  - research/artifacts/total-collapse/paired-family.md
  - research/artifacts/total-collapse/paired-review.md
  - research/artifacts/total-collapse/paired-orbit-audit.md
  - research/artifacts/total-collapse/paired-final-audit.md
  - research/artifacts/total-collapse/paired-stability.md
  - research/artifacts/total-collapse/paired-matrix-review.md
---

Number the finite binary strings and take the set of prefix indices of each infinite string. Two such sets have finite intersection for distinct strings and infinite differences in both directions. Apply the cost order and the individual matrix obstruction to each projection. The older [[continuum-many-subshift-el-groups-pairwise-non-embeddable]] uses Turing-incomparable Sturmian parameters and does not give this growth antichain. No claim for ultraproducts or for arbitrary quotients of products.
