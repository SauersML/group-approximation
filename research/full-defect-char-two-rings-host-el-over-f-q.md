---
rg: 2
id: full-defect-char-two-rings-host-el-over-f-q
kind: claim
title: "A nonzero ring R of characteristic two with ts = 1 and R(1-st)R = R contains EL_m(F_q (x) R), q = 2^20, for every m, in its unit group and in EL_n(R), n at least 2"
distinct_from:
  full-defect-el-groups-not-char-zero-linear-sofic: "that is a statement on rank models, proved with this embedding; this is the embedding"
---

**ESTABLISHED** by `full-defect-char-two-rings-host-el-over-f-q-proof`.

Let `R` be a nonzero associative unital ring with `2 = 0`, and let `s, t in R` with `ts = 1` and `R(1 - st)R = R`. Let `q = 2^20` and `S = F_q (x)_(F_2) R`. Then for every `m >= 1` the group `EL_m(S)` embeds in `R^x`, and in `EL_n(R)` for every `n >= 2`.

This is the step that removes the condition on the ground field in `full-defect-el-groups-not-char-zero-linear-sofic`. It uses no theorem on approximations. The same proof works for every prime `p` and every finite field `F_q` of characteristic `p`.
