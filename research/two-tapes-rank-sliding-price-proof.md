---
rg: 2
id: two-tapes-rank-sliding-price-proof
kind: route
title: "Count every direction over the same logarithmic width"
target: two-tapes-rank-sliding-price
requires: ["two-tapes-rank-weak-greedy", "two-tapes-rank-strict-flag-packing"]
artifacts:
  - research/artifacts/two-tapes-branches/sliding-price.md
---

Use one common adapted basis on W and integrate weak threshold counts over [x,cx] against dx/x. The cost per target direction is at most c/R and each bad coordinate contributes log c. Minimize c/log c. No reader amplification by 33 is assumed proved.
