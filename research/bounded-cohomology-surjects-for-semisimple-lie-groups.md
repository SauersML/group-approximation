---
rg: 2
id: bounded-cohomology-surjects-for-semisimple-lie-groups
kind: claim
title: "For connected semisimple Lie groups with finite centre every continuous cohomology class is bounded (Kupers, Rudenko and Sierra)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Alexander Kupers, Daniil Rudenko and Ismael Sierra, [*On the surjectivity conjectures of Dupont and Monod*](https://arxiv.org/abs/2609.03963), arXiv 2609.03963v1, 3 September 2026, Theorem A.

**Statement.** Let `G` be a connected semisimple Lie group with finite centre. Then the comparison map from the continuous bounded cohomology of `G` to the continuous cohomology of `G`, both with real coefficients, is surjective in every degree.

**The question it answers.** Dupont's question on characteristic classes of flat bundles, which the paper describes as a question about integrals over geodesic simplices, and one half of a problem of Monod: Monod asked whether the map is an isomorphism. Injectivity is not treated; in a later paper the same authors show that it fails for `SL_3(C)` in degree 5 (`bounded-cohomology-comparison-map-is-not-injective`). For infinite centre surjectivity can fail; the paper gives the universal cover of `SL_2(R)`.

**What it gives us.** By `rational-and-real-points-share-bounded-cohomology` the bounded cohomology of the discrete group `SL_d(Q)` equals the continuous bounded cohomology of `SL_d(R)`. So in each degree it is at least as large as the continuous cohomology of `SL_d(R)`. For example `H_b^5(SL_3(Q); R)` is not zero, because the continuous cohomology of `SL_3(R)` is not zero in degree 5.
