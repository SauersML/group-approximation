---
rg: 2
id: fpbs-green-visit-from-operator-threshold
kind: route
title: "Below the operator threshold a random walk makes finitely many expected visits to its own cluster"
target: fpbs-green-visit-criterion-universal
requires:
  - fpbs-operator-threshold-exceeds-pc
---

Let `p_c < p < p_(2->2)`. The function `tau_p(x) = P_p(e <-> x)` is `T_p delta_e`, so it lies in `l2`, with norm at most `||T_p||`. The Green function `g = sum_n P^n delta_e` lies in `l2`, because the walk has spectral radius `rho < 1`. So `A(p) = sum_x g(x) tau_p(x)` is finite by the inequality of Cauchy and Schwarz.
