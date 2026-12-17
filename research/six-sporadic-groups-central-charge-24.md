---
rg: 2
id: six-sporadic-groups-central-charge-24
kind: claim
title: "Of the six sporadic groups outside the monster only J3 acts non-trivially on a holomorphic vertex operator algebra of central charge at most 24, and only on that of the Niemeier lattice with roots A17 E7; a holomorphic one with c = 24 and V_1 = 0 that is not the moonshine module has no elementary abelian group of symmetries of order 8"
---

**In plain words.** The monster is the symmetry group of a vertex algebra of central charge 24. Six of the 26 sporadic groups do not occur inside the
monster, not even as quotients of its subgroups. Could they have a home of the same kind, at the same central charge? For five of them the answer is no. The sixth, J3, does act on one such algebra, but only
because it sits inside an ordinary Lie group, so this is not a new moonshine. It does not matter for this whether the monster's algebra is the only one of its type.

"Holomorphic VOA" = simple, CFT type, self-dual, rational, C2-cofinite, with itself as only irreducible module. The six groups:
J1, J3, J4, O'N, Ly, Ru. V# = moonshine module, M = Monster, V_N = lattice VOA of N.

## Statement

**Theorem 1.** Let V be a holomorphic VOA of central charge at most 24 on which one of the six groups acts non-trivially. Then the group is
J3 and V = V_N, N the Niemeier lattice with root system A17 E7. J3 does act faithfully on this V.

**Theorem 2.** Let V be a holomorphic VOA of central charge 24 with V_1 = 0, not isomorphic to V#. Then every elementary abelian 2-subgroup of
Aut(V) has order at most 4. (The conjecture of Frenkel, Lepowsky and Meurman says that there is no such V.)

**Corollary.** Let V be holomorphic, c = 24, V_1 = 0. Then none of the six groups is a quotient of a finite subgroup of Aut(V).

**The question.** R. E. Borcherds, [*Problems in moonshine*](https://math.berkeley.edu/~reb/papers/iccm/iccm.pdf) (about 2000), Problem 9: "Is there anything like moonshine for the 6 sporadic groups not involved in the monster group?" At the central charge of the monster this says: no for
five of the six, whether or not V# is unique. For J3 there is exactly one such VOA, and the action is not of moonshine type, since J3 acts inside the connected Lie group of V_N, like every finite
subgroup of SL_18. See `moonshine-problem-9-the-six-other-groups`, which stays open: other central charges, superalgebras and modules without a vertex algebra are not touched.

## Relation to earlier work

* The two types of involutions, and the correspondence of involutions and Ising vectors, are known in this setting: M. Miyamoto; H. Yamauchi; for V# see G. Höhn and M. Seysen,
  [arXiv:2508.01037](https://arxiv.org/abs/2508.01037).
* A public notes page (GitHub, yoonwoojeong/flm-uniqueness, 2026) treated involutions for c = 24 and V_1 = 0. It could not be reached any more on 2026-12-17, so we cannot say how much of Theorem 2 it has.
* S. Xu, [*Ising equations and the uniqueness of the moonshine vertex operator algebra*](https://doi.org/10.5281/zenodo.25198086) (Zenodo, 14 December 2026),
  proposes a computer-assisted proof of the conjecture of Frenkel, Lepowsky and Meurman for strongly rational algebras, that is, in the setting of Theorem 2. We read only the abstract. If that proof is right, no V as in Theorem 2
  exists, and the Corollary follows from the known fact that the six groups are not quotients of subgroups of M. The proof given here does not use it.
* We found no earlier text with Theorem 1, Theorem 2 or the Corollary. The search was by web, mostly in excerpts; MathSciNet and zbMATH were not searched.
* Several standard sources of the quoted facts were not opened. The review lists them.

## What stays open

* Which of the six groups are quotients of a finite subgroup of Aut(V), for V holomorphic with c = 24 and V_1 semisimple? J3 is one, by Theorem 1.
* Anything like moonshine for the six groups above central charge 24.

Proof: page `six-sporadic-groups-central-charge-24-proof`.
