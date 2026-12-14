---
rg: 2
id: two-tapes-rank-unitary-interval-proof
kind: route
title: "A stationary window loses one rank at every step"
target: two-tapes-rank-unitary-interval
requires: ["two-tapes-rank-resolvent-parity"]
artifacts:
  - research/artifacts/two-tapes-branches/unitary-tri.md
  - research/artifacts/two-tapes-branches/tri-unit-audit.md
---

Intersect the graph of K with successive bilateral translates. Each step loses at most h+1 dimensions: on the intertwining kernel the final coordinate magnitudes agree, so one zero suffices. The parity set of the restricted resolvent rotates. A rank plateau on a nonzero window would force a nonempty finite invariant set for irrational rotation. The main attachment gives h+2; the referee check saves one.
