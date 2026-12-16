---
rg: 2
id: leavitt-24k-gap-from-nonhyperlinearity
kind: route
title: Nonhyperlinearity makes one of the 24k defect infima positive
target: leavitt-24k-feasibility-has-a-uniform-gap
requires: [binary-leavitt-unit-group-is-not-hyperlinear, binary-leavitt-hyperlinear-iff-24k-feasible]
---

By `binary-leavitt-hyperlinear-iff-24k-feasible`, `H` is hyperlinear iff `Delta_m = 0` for every `m`, where `Delta_m >= 0` is the infimum over `k >= 1` and `U in U(24k)` of the maximal normalized
Hilbert--Schmidt defect over `T_m`. By `binary-leavitt-unit-group-is-not-hyperlinear`, `H` is not hyperlinear. So `Delta_m > 0` for some `m`, and `eta = Delta_m` is the
required bound for all `k` and `U`. The argument gives no explicit `m` or `eta`. QED
