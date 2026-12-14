---
rg: 2
id: two-tapes-rank-magnetic-unitary-proof
kind: route
title: "Freeze interlaced unitary blocks on dyadic intervals"
target: two-tapes-rank-magnetic-unitary
requires: ["two-tapes-rank-magnetic-seams"]
artifacts:
  - research/artifacts/two-tapes-branches/unitary-seams.md
  - research/artifacts/two-tapes-branches/unitary-audit.md
---

Strict returns interlace every sublist of the two spectra. After a common real Möbius transformation a positive rank-one update realizes the second spectrum. Keep one unitary for each aligned block. Each block enters or leaves only constantly often; sum its full size on every change. For all dimensions first fix the number of sheets and vary side length through returns with bounded gaps, then increase sheet count.
