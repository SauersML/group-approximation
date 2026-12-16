---
rg: 2
id: full-defect-el-groups-not-char-zero-linear-sofic
kind: claim
title: Elementary groups over a characteristic-two ring with a full one-sided inverse defect are not linear sofic in characteristic zero
distinct_from:
  full-defect-rings-have-full-hyperlinear-radical: that excludes normalized Hilbert--Schmidt models, in every characteristic of the ring; this excludes normalized rank models over fields of characteristic zero, for rings of characteristic two.
  c-linear-sofic-groups-kill-rigid-compression-defects: that open criterion would exclude characteristic-zero rank models from any rigid pair; this uses the ring structure and no such criterion.
  leavitt-el3-rank-models-over-finite-fields-are-trivial: that open claim is about rank models in the characteristic of the ring; this is about approximating fields of characteristic zero.
---

Let `R` be a countable nonzero associative unital ring with `2 = 0` in `R`. Suppose there are `s, t in R` with `ts = 1` and
`R(1 - st)R = R`. Let `K` be any field of characteristic zero. Then:

1. for every `n >= 2` the group `EL_n(R)` is not linear sofic over `K`;
2. the unit group `R^x` is not linear sofic over `K`.

**Examples.** The binary Leavitt algebra `L_F(1,2)` over any countable field `F` of characteristic two: take `s = s_0`,
`t = t_0`; then `1 - st = s_1 t_1` and `t_1 (s_1 t_1) s_1 = 1`. See `binary-leavitt-units-not-char-zero-linear-sofic`.

**Where it comes from.** The passage from rank models to unitary models is the theorem of the manuscript *A group which
is not linearly sofic* (GPT-6.3 Astra with Gabor Elek, 14 December 2026), here
`char-two-elementary-rank-models-give-unitary-models`. The absence of unitary models is
`full-defect-rings-have-full-hyperlinear-radical`, which rests on the theorem that commutants of
Kazhdan groups are internal (Jihao Liu, manuscript of 20 September 2026; Alekseev--Liu--Thom, arXiv:2609.37761) and on Thom, arXiv:2609.27795. The combination, and the embedding that removes the condition on the ground
field, were worked out in this repository. We found no earlier statement (searched 2026-12-15).

**Rests on** two papers that are not refereed: that manuscript, whose argument is written out here, and the internality theorem
(`kazhdan-commutants-are-internal`). If the second fails, this is open again.

**Limits.** The characteristic of the approximating field is zero. This does not exclude rank models over finite
fields in unbounded dimension, and it does not decide weak soficity.
