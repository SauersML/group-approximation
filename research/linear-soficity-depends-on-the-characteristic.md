---
rg: 2
id: linear-soficity-depends-on-the-characteristic
kind: claim
title: Some finitely generated Kazhdan group is linear sofic over F_2 and over no field of characteristic zero
distinct_from:
  el80-over-double-ring-is-not-char-zero-linear-sofic: that group is not known to have rank models in any characteristic; this one has them in characteristic two.
  binary-leavitt-units-not-char-zero-linear-sofic: that excludes characteristic zero for the binary Leavitt unit group, whose rank models over F_2 are an open question; here both sides are decided.
  linear-sofic-nonsofic-in-every-characteristic: that compares linear soficity with soficity; this compares linear soficity over different fields.
---

**Rests on** `kazhdan-commutants-are-internal`, through its routes. No proof without that theorem is recorded here (count of 16 December 2026, last section of that page).

Let `N` be the sofic group of `linear-sofic-nonsofic-in-every-characteristic`, let `q = 2^20`, and let `F_q[N]` be generated as an `F_q`-algebra by `d` elements, one of which is
`1`. For `m >= 8d` the group `G = EL_m(F_q[N])` is linear sofic over `F_2`, and over no field of characteristic zero.

So linear soficity over `F_2` does not imply linear soficity over `C`. Stolz (arXiv:1309.7830) shows that linear soficity over a field depends only on its characteristic, and after his Corollary 4.13 leaves open
whether a group that is linear sofic in a prime characteristic is linear sofic over `Q`. For the prime `2` the answer is no, given the two inputs below. The converse for a fixed finite field is Question 8.6 of
Arzhantseva--Paunescu (arXiv:1212.6780), and is not touched here.

**What it rests on.** The step from rank models in characteristic zero to unitary models is due to the manuscript *A group which is not linearly sofic* (GPT-6.3 Astra with Gabor
Elek, 14 December 2026); a proof is written out at `char-two-elementary-rank-models-give-unitary-models`. The other deep input is Corollary D of Alekseev--Liu--Thom,
arXiv:2609.37761v2. Neither is refereed as far as we know.
