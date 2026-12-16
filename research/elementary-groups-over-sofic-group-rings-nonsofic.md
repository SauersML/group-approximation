---
rg: 2
id: elementary-groups-over-sofic-group-rings-nonsofic
kind: claim
title: If N is sofic and has a perfect compression pair, then EL_m(Z[N]), m >= 3, is linear sofic over C but not sofic, and the same holds for F_q[N] in characteristic p
distinct_from:
  group-ring-elementary-groups-nonhyperlinear: that is the stronger statement that these groups are not hyperlinear, which needs a second preprint; this needs only Theorem B of Kun--Thom.
  el80-over-double-ring-is-not-char-zero-linear-sofic: that uses a group ring of a group without unitary matrix models to get a group that is not linear sofic; this uses a group ring of a sofic group to get a linear sofic group that is not sofic.
  approximable-base-faithful-lamp-ranks-force-linear-sofic-defects: that is conditional on a rank function on the Kun--Thom wreath ring which nobody has; this is unconditional once the group N is given.
  sofic-lamplighter-host-elementary-groups-are-sofic: that claim implies that EL_3(F_2[N]) is sofic for every finitely generated infinite sofic N; this contradicts it for N with a perfect compression pair.
  group-ring-lef-iff-group-lef-iff-elementary-group-lef: that has the linear soficity of EL_n(F_q[N]) for amenable N and decides when it is LEF; this treats every sofic N and shows that soficity can fail.
---

Let `(N, C)` be a perfect compression pair (`sofic-group-with-a-perfect-compression-pair`), let `m >= 3`, let `k_0` be `Z` or a finite
field `F_q` of characteristic `p`, and put

    Gamma = EL_m(k_0[C])  <=  G = EL_m(k_0[N]).

1. `Gamma` and `G` have property (T), and `Gamma` is infranormal in `G`.
2. There are `g in G`, `z in C_G(Gamma)` and `gamma in Gamma` with `[g z g^-1, gamma] = e_12(r)` for some `r != 0` in `k_0[N]`: the pair has a nontrivial rigid compression defect.
3. `G` is not sofic, by Theorem B of Kun--Thom (arXiv:2608.06222), a preprint of 2026, not refereed as far as we know.
4. If `N` is sofic, then `G` is linear sofic over every field of characteristic `0` when `k_0 = Z`, and over every field of characteristic `p` when
   `k_0 = F_q`. For a field `K` other than `C`, *linear sofic over `K`* means the definition of Arzhantseva--Paunescu with `K` in place of `C`.

`G` is not hyperlinear either; this needs a second preprint and has its own page, `group-ring-elementary-groups-nonhyperlinear`.

**Why property (T) does not help in the rank metric.** The proof of non-soficity needs (T) for `Gamma` and `G`, and for elementary groups (T) costs nothing but finite
generation of the ring. The rank models of `G` come from the ring `k_0[N]`. In the example of `sofic-group-with-a-perfect-compression-pair`, `N` and `C` have no property (T),
and the centralizer of `C` really is not normal. So a compression defect of groups without (T) inside a sofic group becomes a compression defect of Kazhdan groups inside a
linear sofic group.
