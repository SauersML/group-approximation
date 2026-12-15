---
rg: 2
id: two-tapes-rank-soft-cuts-proof
kind: route
title: "Propagate output cuts with coefficient one and weight successive depths"
target: two-tapes-rank-soft-cuts
requires: ["two-tapes-rank-strict-flag-packing"]
artifacts:
  - research/artifacts/two-tapes-branches/robust-trim.md
  - research/artifacts/two-tapes-branches/trim-review.md
---

Pivot degeneration costs at most the incoming codimension plus a reader-dependent error independent of that cut. Intersect over six edges per orientation and weight restriction dimensions geometrically. Pick q, reader threshold and reader before the model limit, with depth sufficient to absorb the initial term. Slow errors and binary tree growth remain barriers.
