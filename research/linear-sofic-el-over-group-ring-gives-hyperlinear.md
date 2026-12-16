---
rg: 2
id: linear-sofic-el-over-group-ring-gives-hyperlinear
kind: claim
title: "If EL_m(F_q[L]), q = 2^20, is linear sofic in characteristic zero for a perfect group L and large m, then L is hyperlinear (Elek)"
distinct_from:
  el80-over-double-ring-is-not-char-zero-linear-sofic: "that applies this to a Kun--Thom double; this is the general statement, which does not use the internality theorem"
  char-two-elementary-rank-models-give-unitary-models: "that gives a unitary model of EL_m that kills no involution; this restricts it to a copy of L"
---

**ESTABLISHED** by `linear-sofic-el-over-group-ring-gives-hyperlinear-proof`.

Let `q = 2^20`. Let `L` be a perfect group that is generated as a monoid by `d - 1` elements, and let `m >= 8d`. If `EL_m(F_q[L])` is linear sofic over some field of characteristic zero, then `L` is hyperlinear.

So a finitely generated perfect group that is not hyperlinear gives a group that is not linear sofic over any field of characteristic zero.

**Source.** *A group which is not linearly sofic*, author line "GPT-6.3 Astra, with minor help of Gabor Elek", https://github.com/GaborElek/non-linearly-sofic, 14 December 2026, Corollary 8, there for the field `C`. The other fields of characteristic zero come from the required claim. Not refereed. The proof is written out in this graph.
