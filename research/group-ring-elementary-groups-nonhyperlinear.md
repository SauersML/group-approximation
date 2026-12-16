---
rg: 2
id: group-ring-elementary-groups-nonhyperlinear
kind: claim
title: If N has a perfect compression pair, then EL_m(Z[N]) and EL_m(F_q[N]), m >= 3, are not hyperlinear
distinct_from:
  elementary-groups-over-sofic-group-rings-nonsofic: that has the compression defect, non-soficity and the rank models, and needs only Theorem B of Kun--Thom; this is the unitary statement and needs Corollary D of Alekseev--Liu--Thom.
---

**Rests on** `kazhdan-commutants-are-internal`, through its routes. No proof without that theorem is recorded here (count of 16 December 2026, last section of that page).

Let `(N, C)` be a perfect compression pair (`sofic-group-with-a-perfect-compression-pair`), `m >= 3`, and `k_0 = Z` or a finite field. Then `EL_m(k_0[N])` is not hyperlinear, and
neither is any group that contains it.

It rests on Corollary D of Alekseev--Liu--Thom, arXiv:2609.37761v2, a preprint of 2026, not refereed as far as we know. For `N` sofic the group `EL_m(Z[N])` is linear sofic over `C`. So
linear sofic groups need not be hyperlinear (`c-linear-sofic-nonhyperlinear-group`).
