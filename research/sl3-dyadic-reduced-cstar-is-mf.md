---
rg: 2
id: sl3-dyadic-reduced-cstar-is-mf
kind: claim
title: The reduced C-star algebra of SL_3(Z[1/2]) is MF
distinct_from:
  sl3z-purely-matricial-field: that asks for genuine finite-dimensional representations of SL_3(Z) converging strongly; this asks only for asymptotic ones, but for the larger group SL_3(Z[1/2]).
  infinite-kazhdan-group-with-mf-reduced-cstar: that asks for any infinite Kazhdan group; this names the one that decides the Burton--Juschenko example.
---

**OPEN.** `C*_r(SL_3(Z[1/2]))` embeds in `prod_n M_(d_n) / sum_n M_(d_n)`.

**Why this group.** By `de-cornulier-thom-reduced-mf-iff-sl3-reduced-mf` this is equivalent to MF of the reduced algebra of the dyadic de
Cornulier--Thom group, which is hyperlinear and nonsofic. A proof would settle
`nonsofic-reduced-mf-group-finite-amenable-radical` and `infinite-kazhdan-group-with-mf-reduced-cstar`. A refutation would remove this example, and every
group containing `SL_3(Z[1/2])`, from the candidates.

It implies that `C*_r(SL_3(Z))` is MF, which is recorded as unknown by Magee and de la Salle (https://arxiv.org/abs/2312.03220). No answer was found in a web
search on 2026-12-15.
