---
rg: 2
id: some-group-is-linear-sofic-over-no-field-proof
kind: route
title: Free product of a witness in characteristic zero and a witness for all positive characteristics
target: some-group-is-linear-sofic-over-no-field
requires: [binary-leavitt-units-not-char-zero-linear-sofic, direct-finiteness-fails-in-every-positive-char, linear-sofic-group-algebra-is-stably-finite]
---

Let `H = L_(F_2)(1,2)^x`. For each prime `p` let `G_p` be the group of `direct-finiteness-fails-in-every-positive-char`. Let `W` be the free product of `H` and all `G_p`. It is countable.
Linear soficity over a field `K` passes to subgroups, by restricting the embedding.

- *Characteristic zero.* `H <= W` is not linear sofic over `K` by `binary-leavitt-units-not-char-zero-linear-sofic`.
- *Characteristic `p`.* If `W` were linear sofic over `K`, so would be `G_p`, and `K[G_p]` would be stably finite by `linear-sofic-group-algebra-is-stably-finite`. But
  `ab = 1 != ba` in `F_p[G_p]`, a unital subring of `K[G_p]`.

So `W` is not linear sofic over any field. QED

*Remark, not used above.* The group `EL_80(F_(2^20)[D])` of `el80-over-double-ring-is-not-char-zero-linear-sofic` can replace `H`.
