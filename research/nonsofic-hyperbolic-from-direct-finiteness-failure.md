---
rg: 2
id: nonsofic-hyperbolic-from-direct-finiteness-failure
kind: route
title: "A hyperbolic group whose group algebra has a one-sided inverse is not sofic"
target: nonsofic-hyperbolic-group
requires:
  - direct-finiteness-fails-in-every-positive-char
  - stable-finiteness-failure-refutes-surjunctivity
  - sofic-groups-are-surjunctive
---

By `direct-finiteness-fails-in-every-positive-char`, for every prime `p` there is a torsion-free word-hyperbolic group `G_p` with `a, b` in `F_p[G_p]` such that `ab = 1` and `ba != 1`. By
`stable-finiteness-failure-refutes-surjunctivity` with `n = 1`, the group `G_p` is not surjunctive. Sofic groups are surjunctive (`sofic-groups-are-surjunctive`), so `G_p` is not sofic.

This argument does not use the theorem of Sandhu and Thom (`nonsofic-hyperbolic-via-sandhu-thom`). For `p = 2` the group is OpenAI's, and for all `p` the statement is due to Mghirbi and Douglas; both are preprints.
