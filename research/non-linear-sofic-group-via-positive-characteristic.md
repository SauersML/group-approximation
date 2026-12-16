---
rg: 2
id: non-linear-sofic-group-via-positive-characteristic
kind: route
title: "A group that is not linear sofic over any field of positive characteristic is not linear sofic over F_2"
target: non-linear-sofic-group
requires: [group-not-linear-sofic-in-any-positive-characteristic-exists]
---

The group of the required claim is countable and not linear sofic over `F_2`. That is the statement of `non-linear-sofic-group` with `F = F_2`.

**Credit and status.** The theorem behind it is due to N. Mghirbi and S. Douglas, arXiv:2611.04599: for every prime `p` there is a torsion-free hyperbolic group `G` with `ab = 1 != ba` in `F_p[G]`. Their Corollary 7.13(c) says that `G` is not linear sofic over any field of characteristic `p`. How far the source and its
Lean file were checked is on `direct-finiteness-fails-in-every-positive-char-citation`. For `p = 2`, the only case used here, OpenAI's example is enough, as they say after that corollary.

**Independence.** This route uses no statement on unitary models: neither `kazhdan-commutants-are-internal`, nor `brin-2v-tracial-collapse`, nor `char-two-elementary-rank-models-give-unitary-models`. It says nothing about fields of characteristic zero.
