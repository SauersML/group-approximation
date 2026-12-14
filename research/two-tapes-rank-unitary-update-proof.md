---
rg: 2
id: two-tapes-rank-unitary-update-proof
kind: route
title: "Compare the sum of past and future window intersections"
target: two-tapes-rank-unitary-update
requires: ["two-tapes-rank-resolvent-parity"]
artifacts:
  - research/artifacts/two-tapes-branches/unitary-seams.md
  - research/artifacts/two-tapes-branches/unitary-audit.md
---

Extend time cyclically. Equal rational ranks on the two halves and their intersection preserve determinant parity on their sum, even if the sum has larger rank. Charge a rank drop otherwise. At scale l the lost dimensions for the sums cost 2C_l−C_{2l}; divide by l and telescope dyadically. The same trick with more widely spaced endpoints gives the tradeoff.
