---
rg: 2
id: two-tapes-fresh-probes-proof
kind: route
title: "Add a missing permutation to a largest separated family"
target: two-tapes-fresh-probes
requires: ["two-tapes-partition-contraction"]
artifacts:
  - research/artifacts/two-tapes-branches/split-audit.md
---

The missing permutation and one-step packing give an internal half cut. Repair inside cells if their ambient boundary is small; otherwise color the side partition and move its witness into the opposite half. Apply the contractions in matching directions. See sections 1 and 3 of the audit.
