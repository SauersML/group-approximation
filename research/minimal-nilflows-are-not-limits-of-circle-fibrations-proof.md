---
rg: 2
id: minimal-nilflows-are-not-limits-of-circle-fibrations-proof
kind: route
title: "The fibre is zero in real homology, so all invariant measures of the fibrations have mean displacement zero, and this passes to the limit"
target: minimal-nilflows-are-not-limits-of-circle-fibrations
requires: []
---

The Euler number is not 0, so a multiple of the fibre bounds, and the fibre is 0 in `H_1(M; R)`. This stays so after a homeomorphism of `M`. So every orbit of `S_n` is a closed curve that is 0 in `H_1(M; R)`.

Let `a` be a closed 1-form and `f_n(x)` the integral of `a` along the orbit of `S_n` from `x` during the time 1. Along one full period the mean of `f_n` is 0. So the integral of `f_n` is 0 for every invariant probability measure `mu_n` of `S_n`. As `S_n -> S` uniformly on bounded times, `f_n` converges uniformly to the same function `f` for `S`. A weak limit `mu` of the measures `mu_n` is invariant under `S`, and the integral of `f` against `mu` is 0. This holds for all closed 1-forms, with the same `mu`. So the asymptotic cycle of `mu` is 0.

A nilflow in the direction `(a, b, c)`, with `c` along the fibre, has the mean displacements `a` and `b` for the two forms that come from the torus, for every invariant measure. If both are 0, its orbits are the fibres, and it is not minimal. QED
