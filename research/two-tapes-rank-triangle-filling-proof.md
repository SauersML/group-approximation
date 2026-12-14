---
rg: 2
id: two-tapes-rank-triangle-filling-proof
kind: route
title: "Use a different equivariant anchor at each vertex"
target: two-tapes-rank-triangle-filling
requires: ["two-tapes-rank-row-column"]
artifacts:
  - research/artifacts/two-tapes-branches/quiver-loss.md
---

Subtract the filling from the row cochain and add it to the column cochain. Anchor each resulting cocycle at the inverse row or column label respectively. For the converse split the simultaneous row-column approximation, translate and subtract its row coboundary.
