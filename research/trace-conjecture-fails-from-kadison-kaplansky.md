---
rg: 2
id: trace-conjecture-fails-from-kadison-kaplansky
kind: route
title: "The trace is faithful, so a projection other than 0 and 1 has a trace strictly between 0 and 1"
target: torsion-free-trace-conjecture-fails-for-1x1-matrices
requires:
  - kadison-kaplansky-counterexample-exists
---

By `kadison-kaplansky-counterexample-exists` there is a torsion-free group `G`, which by the cited theorem may be taken finitely generated, and a projection `p` in `C*_r(G)` other than `0` and `1`. The canonical trace is faithful, and
`p` and `1 - p` are positive and not zero. So `τ(p) > 0` and `1 - τ(p) = τ(1 - p) > 0`.
