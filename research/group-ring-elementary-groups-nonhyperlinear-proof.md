---
rg: 2
id: group-ring-elementary-groups-nonhyperlinear-proof
kind: route
title: The centralizer of EL_m(k_0[C]) is not normal, so Corollary D of Alekseev--Liu--Thom applies
target: group-ring-elementary-groups-nonhyperlinear
requires:
  - elementary-groups-over-sofic-group-rings-nonsofic
  - hyperlinear-infranormal-pair-centralizer-is-normal
---

Let `Gamma = EL_m(k_0[C]) <= G = EL_m(k_0[N])`. By items 1 and 2 of `elementary-groups-over-sofic-group-rings-nonsofic`, which do not use that `N` is sofic, both groups have property (T), `Gamma` is infranormal in `G`, and
`[g z g^-1, gamma] != 1` for some `g in G`, `z in C_G(Gamma)`, `gamma in Gamma`. So `C_G(Gamma)` is not normal in `G`. If `G` were hyperlinear,
`hyperlinear-infranormal-pair-centralizer-is-normal` would make it normal. Hyperlinearity passes to subgroups.

**Review.** This was part of section 5 of `elementary-groups-over-sofic-group-rings-proof` until 2026-12-15, and the reviews in
`research-reviews/elementary-groups-over-sofic-group-rings-proof.md` cover it. It was moved here so that non-soficity does not appear to depend on Corollary D.
