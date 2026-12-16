---
rg: 2
id: nonsofic-reduced-mf-group-via-sl3-dyadic
kind: route
title: If the reduced C-star algebra of SL_3(Z[1/2]) is MF, the free product of the dyadic de Cornulier--Thom group with Z is the required group
target: nonsofic-reduced-mf-group-finite-amenable-radical
requires:
  - sl3-dyadic-reduced-cstar-is-mf
  - de-cornulier-thom-reduced-mf-iff-sl3-reduced-mf
  - reduced-trace-mf-passes-to-free-product-with-z
  - dyadic-de-cornulier-thom-group-is-nonsofic
---

Let `K` be the dyadic de Cornulier--Thom group and `G = K * Z`, a countable group.

* `G` is nonsofic, because it contains the nonsofic group `K` and soficity passes to subgroups.
* By `sl3-dyadic-reduced-cstar-is-mf` and the implication from 1 to 4 in `de-cornulier-thom-reduced-mf-iff-sl3-reduced-mf` for `l = 2`,
  `C*_r(G)` is MF. The implication from 1 to 3 there says that `K` is reduced trace-MF.
* `K` is infinite, so by `reduced-trace-mf-passes-to-free-product-with-z` the amenable radical of `G` is trivial, hence finite.

So `G` is a nonsofic group with MF reduced C-star algebra and finite amenable radical.
