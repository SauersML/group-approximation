---
rg: 2
id: two-tapes-rank-tensor-price-proof
kind: route
title: "Optimize independent evaluations under two flags"
target: two-tapes-rank-tensor-price
requires: ["two-tapes-rank-strict-flag-packing"]
artifacts:
  - research/artifacts/two-tapes-branches/tropical-twin.md
---

Minimize the greedy weighted matroid value plus a log input penalty and a power output penalty. Row degeneration preserves total output penalty and allows comparison on tensor thresholds. A transpose-stable example shows both optimized loads may concentrate simultaneously; no unconditional conclusion.
