---
rg: 2
id: normal-rf-subgroups-product-can-be-nonsofic
kind: claim
title: "A finitely generated group that is not sofic can be the product of two normal residually finite subgroups, so a largest normal sofic subgroup need not exist"
distinct_from:
  normal-rf-subgroups-product-can-be-nonhyperlinear: "that is the same group and the stronger conclusion, by the internality theorem; this needs only Kun and Thom"
---

**ESTABLISHED, given Theorems A and E of Kun and Thom,** arXiv:2608.06222, by `normal-rf-subgroups-product-can-be-nonsofic-proof`.

There is a finitely generated group `P` with normal subgroups `N_1`, `N_2` such that `P = N_1 N_2`, `N_1` and `N_2` are residually finite, the intersection of `N_1` and `N_2` is an elementary abelian 2-group, and `P` is not sofic. So `P` has no largest normal sofic subgroup, and it has at least two maximal ones.

This answers Open question 11.1 (P. de la Harpe) of V. G. Pestov, *Hyperlinear and sofic groups: a brief guide*, arXiv:0804.3968v8, p. 23, in the negative for soficity: "Can one define the sofic radical or the hyperlinear radical of a group?" Here the radical is meant as a largest normal sofic subgroup, like the amenable radical, and the
permanence property that the survey asks for fails.

**In Lean 4 since 16 December 2026**, for `q = 2`, `r = d = 3`, with no hypothesis and only the axioms propext, Classical.choice and Quot.sound (commit 5c346f091): `GroupApproximation/SurjunctiveNonsofic/NoSoficRadical.lean`, theorems `exists_fg_product_of_normal_residuallyFinite_not_isSofic`, `not_forall_isSofic_sup_of_normal` and `exists_fg_no_largest_normal_sofic`. The theorem of Kun and Thom is proved there too in this case.

**A shorter answer.** `no-sofic-radical-and-no-hyperlinear-radical` answers the same question for both radicals with two normal *free* subgroups: by a theorem of Hall and Hartley, quoted in 1965, every group embeds in a product of two such subgroups. What this page adds to it is that the intersection of the two normal subgroups can be abelian.

**Why it is stated separately.** `normal-rf-subgroups-product-can-be-nonhyperlinear` says that the same group is not hyperlinear. That needs the internality theorem for commutants of Kazhdan groups. The statement here does not. The construction, the sources and the history are from that page.
