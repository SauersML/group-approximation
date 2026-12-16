---
rg: 2
id: hill-extensions-over-sp10z-are-nonsofic
kind: claim
title: For g >= 5 and every n >= 2 some finite-index subgroup of Sp(2g,Z) has a nonsofic central extension by Z/n, finitely presented and with property (T) (given Section 2 of Thom's preprint)
distinct_from:
  hill-extensions-over-sl6z-are-nonsofic: that is over finite-index subgroups of SL(d,Z), d >= 6; this is over finite-index subgroups of Sp(2g,Z), g >= 5.
  thom-deligne-extensions-nonsofic-in-genus-at-least-5: that has kernels of order m >= 3 over the full group Sp(2g,Z); here n = 2 is allowed, over a subgroup of finite index that is not named.
---

**Statement.** Let `g >= 5` and `n >= 2`. Let `1 -> Z/n -> E -> Upsilon -> 1` be a central extension of a finite-index subgroup `Upsilon` of `Sp(2g,Z)` such that every subgroup of finite index in `E` contains `Z/n`. Such extensions exist by Hill (`hill-arithmetic-groups-have-persistent-extensions`).

1. `E` is finitely presented, has property (T) and is not sofic.
2. Every homomorphism from `E` to a sofic group kills `Z/n`. So every homomorphism from `E` to a sofic group factors through `Upsilon`, which is itself sofic.

**One subgroup for all n.** For `Sp(2g,Z)` Hill's theorem is not needed (remark of the referee `sp-lattice-referee-2`). Let `E_g` be Deligne's extension of `Sp(2g,Z)` by an infinite cyclic group `Z`. By Deligne (C. R. Acad. Sci. Paris 287 (1978), A203--A208) every finite-index subgroup of `E_g` contains `2Z`, and `E_g/2Z` is residually finite (Thom's preprint, end of Section 5.2, by Benson, Campagnolo, Ranicki and Rovi, Algebr. Geom. Topol. 18 (2018), 4069--4091). Choose a finite-index subgroup of `E_g/2Z` that does not contain the nontrivial element of `Z/2Z`, and let `Phi` be its preimage in `E_g`. Then `Phi` meets `Z` in `2Z`, so `Phi` is a central extension by `2Z` of a finite-index subgroup `Upsilon` of `Sp(2g,Z)`, and every finite-index subgroup of `Phi` contains `2Z`. For each `n >= 2` the group `Phi/2nZ` is an extension as in the statement, over the same `Upsilon`.

**Trust.** Nonsoficity and item 2 depend on `finite-by-sp10z-lattice-sofic-iff-rf`, and so on Section 2 of Thom, https://arxiv.org/abs/2612.24298, which is not refereed. This is not a priority claim.
