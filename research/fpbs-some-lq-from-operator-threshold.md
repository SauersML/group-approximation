---
rg: 2
id: fpbs-some-lq-from-operator-threshold
kind: route
title: "Two independent infinite clusters of the origin meet in a set of finite mean size below the operator threshold"
target: fpbs-two-point-some-lq-above-pc-universal
requires:
  - fpbs-operator-threshold-exceeds-pc
---

Let `p_c < p < p_(2->2)`. The function `tau_p(x) = P_p(e <-> x)` is `T_p delta_e`, so it lies in `l2`, with norm at most `||T_p||`. Take `k = 2`. The mean size of the intersection of the two infinite clusters of the origin is at most `sum_x tau_p(x)^2 < infinity`.
