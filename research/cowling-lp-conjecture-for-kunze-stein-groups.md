---
rg: 2
id: cowling-lp-conjecture-for-kunze-stein-groups
kind: claim
title: "For irreducible unitary representations of semisimple groups, one nonzero matrix coefficient in L^p with p > 2 forces all of them into L^p (Liang)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Siwei Liang, [*On Cowling's L^p-integrability conjecture for Kunze–Stein groups*](https://arxiv.org/abs/2609.17052), arXiv 2609.17052v1, 15 September 2026, Theorem 1.4 and Proposition 5.1.

**Statement.** Let `𝒦` be the smallest class of locally compact second countable groups that contains the compact groups, the connected semisimple Lie groups with finite center, the groups of `F`-points of simply connected simple algebraic groups over nondiscrete totally disconnected local fields `F`, and the closed CCR subgroups of automorphism groups of thick homogeneous or semihomogeneous trees that are transitive on the boundary, and that is closed under finite direct products, closed subgroups and overgroups of finite index, and quotients by compact normal subgroups.
1. Let `G` be in `𝒦`, `π` an irreducible unitary representation of `G` and `2 < p < ∞`. If one nonzero matrix coefficient of `π` lies in `L^p(G)`, then there is `q < p` such that all matrix coefficients of `π` lie in `L^q(G)`.
2. This fails for cyclic representations in place of irreducible ones: for each `p` with `2 < p < ∞` the group `SL_2(R)` has a unitary representation with a cyclic vector whose own matrix coefficient lies in `L^p`, while not all matrix coefficients do.

**The question it answers.** Part 1 is a strengthening of a conjecture of Cowling of 1978, for the groups in `𝒦`. Part 2 disproves a version of the conjecture for cyclic representations, formulated by Samei and Wiersma.

**What it gives us.** The condition CCR for tree groups should always hold, given another preprint: by `two-transitive-tree-groups-are-type-i` the irreducible representations of a closed group that is two-transitive on the boundary have finite-dimensional spaces of vectors fixed by a compact open subgroup. A closed noncompact group that is transitive on the boundary is two-transitive on it, and compact groups are CCR anyway. The finite dimensions imply CCR, because every continuous function with compact support is a limit in `L^1` of functions that are invariant under such subgroups.
