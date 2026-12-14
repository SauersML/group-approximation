---
rg: 2
id: two-tapes-rank-magnetic-small-counter-proof
kind: route
title: "Sort words, pad by smaller tensor blocks and take a Schur complement"
target: two-tapes-rank-magnetic-small-counter
requires: ["two-tapes-rank-magnetic-seams", "two-tapes-rank-magnetic-threshold"]
artifacts:
  - research/artifacts/two-tapes-branches/hankel-increment.md
  - research/artifacts/two-tapes-branches/seam-audit.md
---

Sorting ordered words costs O_d(R²) swaps, and the padding costs O_d(m^(1−2/(d+1))) per swap. For R=1 the Schur complement has boundedly many such blocks. At growing radius the different upper bounds allow different constructions. For these particular sheet words, the auditor isolates R disjoint Vandermonde blocks of rank R on each sufficiently covered fiber, proving quadratic growth up to saturation.
