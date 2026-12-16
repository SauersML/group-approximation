---
rg: 2
id: coherent-rfrs-2-groups-are-approximately-treeable-proof
kind: route
title: Virtually free-by-cyclic groups are approximately treeable by two extensions with amenable quotient, and approximately treeable groups have b_2^(2) = 0
target: coherent-rfrs-2-groups-are-approximately-treeable
requires:
  - broken-2-cells-at-least-second-l2-betti-number
---

*1, 2 and 3 are equivalent.* S. Fisher and P. Sanchez-Peralta, *Coherent RFRS groups*, arXiv:2603.16763v1, Corollary 1.6, items (1), (6), (7). The free kernel in (7) need not be finitely generated.

*3 implies 4.* Let `G_1` be a subgroup of finite index in `G` with a free normal subgroup `E` such that `G_1/E` is cyclic. Let `G_0` be the intersection of the conjugates of `G_1` in `G`. It is normal of finite index in `G`, and `G_0` modulo the free group `E` intersected with `G_0` is
cyclic. Free groups are treeable, so approximately treeable. A group with an approximately treeable normal subgroup and amenable quotient is approximately treeable (I. Goldbring, B. Seward, R. Tucker-Drob, arXiv:2507.03195, Lemma 7.2). Apply this to
the free group in `G_0` and then to `G_0` in `G`.

*4 implies 2.* D. Gaboriau, arXiv:math/0405458, Theorem 0.8.

*4 implies 5 implies 2, if `G` is finitely presented.* The first step is Proposition 3.3 of `broken-2-cells-at-least-second-l2-betti-number`, for every finite presentation. By Proposition 3.1 there, `td(P) = 0` for one finite presentation is the same as for all. The
second step is Theorem 1 there. QED
