---
rg: 2
id: fpbs-lq-threshold-gap-from-operator-threshold
kind: route
title: "Below the operator threshold the two-point function is square summable"
target: fpbs-two-point-lq-threshold-gap-universal
requires:
  - fpbs-operator-threshold-exceeds-pc
---

Let `p_c < p < p_(2->2)`. The function `tau_p(x) = P_p(e <-> x)` is `T_p delta_e`, so it lies in `l2`, with norm at most `||T_p||`. Since `0 <= tau_p <= 1`, also `sum_x tau_p(x)^q < infinity` for every `q >= 2`. Hence `p_q >= p_(2->2) > p_c`.
