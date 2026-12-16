---
rg: 2
id: c-linear-sofic-nonhyperlinear-group
kind: claim
title: Some group is linear sofic over C and not hyperlinear
distinct_from:
  linear-sofic-nonsofic-group: that asks only that the group is not sofic; this asks that it is not even hyperlinear, which is stronger.
---

**Rests on** `kazhdan-commutants-are-internal`, through its routes. No proof without that theorem is recorded here (count of 16 December 2026, last section of that page).

**ESTABLISHED, given Corollary D of arXiv:2609.37761v2 (preprint; 2026-12-15)**, by `c-linear-sofic-nonhyperlinear-via-group-rings`: the group `EL_3(Z[N])` of
`linear-sofic-nonsofic-in-every-characteristic`, which is not hyperlinear by `group-ring-elementary-groups-nonhyperlinear`.

There is a countable group that is linear sofic over `C` (normalized rank metric) and not hyperlinear
(normalized Hilbert--Schmidt metric).

- It would answer Question 8.5 of Arzhantseva--Paunescu in the negative, by route
  `linear-sofic-nonsofic-via-c-linear-nonhyperlinear`.
- The first candidate was a Kun--Thom wreath product, which is still undecided. It is not hyperlinear (`kun-thom-wreath-family-is-not-hyperlinear`), and
  whether it is linear sofic is `kun-thom-wreath-linear-sofic`.
