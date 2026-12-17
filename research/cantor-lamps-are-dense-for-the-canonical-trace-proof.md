---
rg: 2
id: cantor-lamps-are-dense-for-the-canonical-trace-proof
kind: route
title: "Cut a clopen set into k pieces: the chance that all lamps on it are off is at most |S| to the power -k"
target: cantor-lamps-are-dense-for-the-canonical-trace
requires: []
---

Let `c` be a clopen set that is not empty, and cut it into `k` clopen pieces that are not empty. The functions that are constant on each piece and 1 outside `c` form a finite subgroup of `H_c` that is isomorphic to `S^k`. In the von Neumann algebra of `G` the projection onto its fixed vectors is the average of its elements, so its canonical trace is `|S|^(-k)`.

Every vector fixed by `H_c` is fixed by this subgroup. So `1 - t(q(c)) ≤ |S|^(-k)`. This holds for every `k`, so `t(q(c)) = 1`, and `K` meets `c` with probability 1.

`X` has only countably many clopen sets. So with probability 1 the set `K` meets every clopen set that is not empty. Then `K` is dense, and since it is closed, `K = X`. QED
