---
rg: 2
id: two-tapes-rank-triangle-all-radii-proof
kind: route
title: "Cut only for the estimate and expose triangular Vandermonde minors"
target: two-tapes-rank-triangle-all-radii
requires: ["two-tapes-rank-triangle-cascade"]
artifacts:
  - research/artifacts/two-tapes-branches/beyond-sheet.md
  - research/artifacts/two-tapes-branches/triangular-ref.md
  - research/artifacts/two-tapes-branches/pencil-check.md
---

Remove the low-rank repairs and cut between head and tail for comparing positive powers, charging tail dimension once. Return to invertible shifts before reversing powers. For the matching example, select input and output layers indexed by delay j: transfer cannot happen earlier than the first exit, giving a triangular minor whose diagonal blocks have rank r.
