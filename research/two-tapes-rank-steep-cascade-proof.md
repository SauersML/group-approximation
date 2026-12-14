---
rg: 2
id: two-tapes-rank-steep-cascade-proof
kind: route
title: "Reuse a slope across scales and repair a nondivisible column in two steps"
target: two-tapes-rank-steep-cascade
requires: ["two-tapes-rank-diagonal-flux"]
artifacts:
  - research/artifacts/two-tapes-branches/beyond-sheet.md
  - research/artifacts/two-tapes-branches/triangular-ref.md
  - research/artifacts/two-tapes-branches/pencil-check.md
---

Pool each of H layers of the steep diagonal across all scales, paying O(H²) only once. The failed direct short-column transfer would couple different lines. Instead transfer first to an auxiliary column at the correct abscissa, then pool on the correct line. This costs O(N+H²) at N scales. Use H of order (log m)^(1/3), pass to the width before the first dimension crossing and recurse on O(√m) leftovers. The pencil audit checks the successful repair; the earlier triangular audit concerns the simpler dyadic construction.
