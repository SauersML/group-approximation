---
rg: 2
id: two-tapes-rank-star-regret-proof
kind: route
title: "Predict the next star against coupled histories"
target: two-tapes-rank-star-regret
requires: []
artifacts:
  - research/artifacts/two-tapes-branches/rank-intersection.md
---

Online squared-loss regret compares a prefix predictor with the barycenter after seeing the entire graph. Simulate many disjoint prefixes against one shared star. Their predictor law is close to a product even though each predictor can retain information about that star. Apply the variance inequality once more for the other direction.
