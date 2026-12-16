---
rg: 2
id: el-over-2v-group-ring-not-char-zero-linear-sofic
kind: claim
title: "For large m, EL_m(F_(2^20)[2V]) over the group ring of Brin's group 2V is not linear sofic over any field of characteristic zero"
distinct_from:
  el80-over-double-ring-is-not-char-zero-linear-sofic: "that is the group of the source, over a Kun--Thom double, and rests on the internality theorem; this replaces the double by 2V and does not"
  binary-leavitt-units-not-char-zero-linear-sofic: "that is a finitely presented simple group and rests on the internality theorem; this group is not simple, since it maps onto SL_m(F_q), but it does not rest on that theorem"
---

**ESTABLISHED, given the two inputs named below,** by `el-over-2v-group-ring-not-char-zero-linear-sofic-proof`.

Let `q = 2^20`, let `2V` be generated as a monoid by `d - 1` elements, and let `m >= 8d`. Then `EL_m(F_q[2V])` is a finitely generated group that is not linear sofic over any field of characteristic zero.

**What it rests on.** Two things. First, Elek's step from rank models to unitary models, written out at `char-two-elementary-rank-models-give-unitary-models`; the source is an unrefereed manuscript. Second, that `2V` is not hyperlinear, which is proved in Lean without assumptions (`GroupApproximation/TwoTapes/Solution.lean`; see `brin-2v-is-fp-simple-with-trivial-tracial-models`). Elek's step and the deduction here are not in Lean. It does not use
`kazhdan-commutants-are-internal`.
