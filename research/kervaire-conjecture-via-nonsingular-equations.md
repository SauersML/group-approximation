---
rg: 2
id: kervaire-conjecture-via-nonsingular-equations
kind: route
title: The Kervaire conjecture follows from the embedding theorem for equations with nonzero exponent sum
target: kervaire-conjecture-holds-for-all-groups
requires: [kervaire-laudenbach-nonsingular-conjecture]
---

Let `A` be a nontrivial group, `w` in `A * <t>`, and let `d` be the sum of the exponents of `t` in `w`. Put
`Q = (A * <t>) / <<w>>`.

- If `d` is not 0, then `A` embeds in `Q` by `kervaire-laudenbach-nonsingular-conjecture`. So `Q` is not trivial.
- If `d = 0`, send `A` to 0 and `t` to 1. This maps `A * <t>` onto `Z` and kills `w`, so `Q` maps onto `Z`.
