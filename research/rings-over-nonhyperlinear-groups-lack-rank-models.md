---
rg: 2
id: rings-over-nonhyperlinear-groups-lack-rank-models
kind: claim
title: "If a countable ring R of characteristic two has ts = 1, R(1-st)R = R and a finitely generated perfect nonhyperlinear group of units, then R^x and EL_n(R), n at least 2, are not linear sofic over any field of characteristic zero"
distinct_from:
  full-defect-el-groups-not-char-zero-linear-sofic: "that has no condition on a subgroup, and rests on the internality theorem; this asks for a nonhyperlinear group of units and does not"
  linear-sofic-el-over-group-ring-gives-hyperlinear: "that is about the group ring of L and large m; this is about rings with a full defect, and reaches the unit group itself and all n at least 2"
---

**ESTABLISHED** by `rings-over-nonhyperlinear-groups-lack-rank-models-proof`.

Let `R` be a countable associative unital ring with `2 = 0`. Suppose

1. there are `s, t in R` with `ts = 1` and `R(1 - st)R = R`;
2. the unit group `R^x` contains a finitely generated perfect group `H` that is not hyperlinear.

Let `K` be a field of characteristic zero. Then neither `R^x` nor `EL_n(R)`, `n >= 2`, is linear sofic over `K`.

**Compare.** `full-defect-el-groups-not-char-zero-linear-sofic` has the same conclusion without condition 2. It rests on the internality theorem for commutants of Kazhdan groups. Here condition 2 takes its place, and no such theorem is used.

**Credit.** The passage from rank models to unitary models is from *A group which is not linearly sofic*, GPT-6.3 Astra with Gabor Elek, 14 December 2026, not refereed; it is written out at `char-two-elementary-rank-models-give-unitary-models`.
