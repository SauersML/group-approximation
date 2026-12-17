---
rg: 2
id: residually-finite-ordered-von-neumann-group-proof
kind: route
title: "Proof: finite p-groups are soluble, and that is all the order needs to know"
target: residually-finite-ordered-von-neumann-group
requires:
  - torsion-comes-off-for-free
  - check-finite-groups-keep-the-monster
---

**The groups `G`.** Osin's groups are finitely generated infinite residually finite `p`-groups with positive rank gradient, and he states that they are not amenable for this reason.

**1.** Every finite quotient of `G` is a finite `p`-group, so it is soluble. `G` is residually finite, so every finite set of its elements is mapped injectively to a finite quotient. So `G` is locally embeddable into finite soluble groups. By Corollary 2 of `check-finite-groups-keep-the-monster`, `F/R''` has a two-sided order.

**2.** Residually finite passes from `G` to `F/R''`, by line 13 of the table in `torsion-comes-off-for-free`.

**3.** `G` is a quotient of `B`, and `G` is not amenable.

**4.** The kernel of `B -> G` is `R/R''`, a metabelian group. A free subgroup `H` of rank 2 would meet it in a metabelian normal subgroup of `H`, that is, in 1. Then `H` would embed in the torsion group `G`. QED

**The remark on nilpotent quotients.** Let `N` be a torsion-free nilpotent quotient of `B`. The image `N_1` of `R/R''` is metabelian, and `N/N_1` is a finitely generated nilpotent torsion group, so it is finite. A torsion-free nilpotent group and a subgroup of finite index have the same Malcev completion, so `N` is metabelian too. So `F''` is mapped to 1 in every such `N`. If `B` were residually torsion-free nilpotent, we would have `F'' <= R''`, so `F'' = R''`, and `G = F/R` would be a quotient of the soluble group `F/F''`. But `G` is not amenable.
