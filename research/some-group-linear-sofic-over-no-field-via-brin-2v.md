---
rg: 2
id: some-group-linear-sofic-over-no-field-via-brin-2v
kind: route
title: "Free product of the 2V witness in characteristic zero and a witness for all positive characteristics"
target: some-group-is-linear-sofic-over-no-field
requires: [el-over-2v-group-ring-not-char-zero-linear-sofic, direct-finiteness-fails-in-every-positive-char, linear-sofic-group-algebra-is-stably-finite]
---

For each prime `p` let `G_p` be the group of `direct-finiteness-fails-in-every-positive-char`. Let `W` be the free product of `H = EL_m(F_(2^20)[2V])`, `m` large, and all `G_p`. It is countable. Linear soficity over a field `K` passes to subgroups.

- *Characteristic zero.* `H <= W` is not linear sofic over `K`, by `el-over-2v-group-ring-not-char-zero-linear-sofic`.
- *Characteristic `p`.* If `W` were linear sofic over `K`, so would be `G_p`, and `K[G_p]` would be stably finite by `linear-sofic-group-algebra-is-stably-finite`. But `ab = 1 != ba` in `F_p[G_p]`, a unital subring of `K[G_p]`.

So `W` is not linear sofic over any field. QED
