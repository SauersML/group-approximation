---
rg: 2
id: subshift-lef-growth-complexity-via-periods
kind: route
title: "Combine the linear-scale bound with a cyclic window model modulo scalars"
target: subshift-elementary-group-lef-growth-tracks-complexity
requires: ["subshift-lef-growth-linear-times-complexity"]
artifacts:
  - research/artifacts/total-collapse/lef-cylinders.md
  - research/artifacts/total-collapse/lef-final-audit.md
---

Take n=floor(r/500000) for r at least 500000. Then n≥ceil(r/1000000). For the upper bound cover every length 4r+1 word by a cyclic walk of length at most p_X(4r+1)². Distinct diagonals separate all degrees through 2r. Scalar coincidence after evaluation implies scalar coincidence before evaluation, so projectivization gives log_q L(r)<9p_X(4r+1)^4. The natural-log multiplier depends on the fixed field, not X. See the final audit for the common scale and the attachment for the full scalar check. Compare [[subshift-elementary-group-lef-growth-complexity-bounds]].
