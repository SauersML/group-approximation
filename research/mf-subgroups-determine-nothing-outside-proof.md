---
rg: 2
id: mf-subgroups-determine-nothing-outside-proof
kind: route
title: "Embed the double of the group over the subgroup and look at its two copies of the group"
target: mf-subgroups-determine-nothing-outside
requires:
  - mf-is-invariant-under-symmetric-doubling
---

Let `D = G *_F G`, with the two canonical maps `i, j : G → D`. By the normal form theorem for amalgamated products both are injective, `i = j` on `F`, and `i(G)` and `j(G)` meet exactly in `i(F)`.

Suppose `i(g) = j(h)`. Then this element lies in `i(F)`, so `g` lies in `F`, and `j(h) = i(g) = j(g)` gives `h = g`. Conversely `i(g) = j(g)` for `g` in `F`.

By `mf-is-invariant-under-symmetric-doubling` the group `D` is MF. That theorem has no condition on `F`. So there is an injective homomorphism `c` from `D` to the unitary group of a norm corona. Put `a = c i` and `b = c j`. QED
