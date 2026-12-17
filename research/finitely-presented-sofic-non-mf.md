---
rg: 2
id: finitely-presented-sofic-non-mf
kind: claim
title: A finitely presented sofic and hyperlinear group that is not MF
root: true
distinct_from:
  sofic-non-mf-witness: That established claim gives the FINITELY GENERATED Clifford witness `W`; this gives the finitely presented source `E` itself, which is a strictly stronger separation.
  literal-group-sofic: That claim is soficity of `E` alone; this packages soficity together with finite presentation and failure of MF as the separation statement.
  hyperlinear-not-imply-mf: That claim needs only some hyperlinear non-MF group and is served by the finitely generated witness; this one asserts the finitely presented, simultaneously sofic statement.
  literal-group-fails-mf-conventions: That records which MF conventions `E` fails; this adds the positive approximation side.
  literal-group-not-sofic: That claim (refuted) denies soficity of `E`; this one asserts it, together with finite presentation and failure of MF.
  hyperlinear-nonsofic-group: That root wants a hyperlinear group that is NOT sofic; this group is sofic, and the property it lacks is MF, not soficity.
  torsion-free-finitely-presented-non-mf: That asks for a torsion-free non-MF group; this group has a central involution, and the content added here is the positive approximation side.
  non-hyperlinear-group: That asks for a group failing hyperlinearity; this group is hyperlinear and fails only MF.
artifacts:
  - notes/LITERAL_GROUP_IS_SOFIC_2026-08-14.md
  - non_mf_groups_exist.tex
---

The literal forty-one-relator group `E` is finitely presented, sofic, and
hyperlinear, and is not MF in any of the formalized operator-norm
matrix-corona conventions.

This strengthens Theorem E of the manuscript from the finitely generated
witness `W = ClLamp(X) semidirect V` to the finitely presented source, and it
separates the two approximation radicals on one finitely presented group:

    Rad_sof(E) = 1   while   {1,w} <= Rad_MF(E),  w != 1.

**Dates.** The first group that is not MF is due to Sauers. The written proof has been public in this repository since 13 August 2026: Theorem A in the [text of that day](https://github.com/SauersML/group-approximation/blob/525a068bf1dd018c64c3aaf616bbacd7deaeaaf6/non_mf_groups_exist.tex). A complete Lean proof that such groups exist has been public since the same day, see below. A Lean proof for the group `E` was [registered](https://palomar-registry.org/entry?id=PALOMAR-2026-08-24-000006&version=1) at Palomar on 24 August 2026. C. Eckhardt gave examples on 28 August 2026 (https://arxiv.org/abs/2608.28772).

**The Lean proof of 13 August.** Its [theorem](https://github.com/SauersML/group-approximation/blob/1152205bd2c67d51ce5d7051b85a42e59501127c/GroupApproximation/Sofic/ExplicitNonMFTheorem.lean) says that there is a finitely presented group that is not MF. Nothing is assumed: property (T) is proved there as well, and [GitHub's build of that day](https://github.com/SauersML/group-approximation/actions/runs/31663169610) passed, with a check that only the three standard axioms of Lean are used. The groups in it are made by the same construction as `E`, but from the elementary group of rank four over the binary Leavitt algebra instead of `Z^3 x| SL_3(Z)`. One of them is defined explicitly and is countable. The finitely presented one depends on a choice and is not written out. For the group `E` itself the Lean theorem without assumptions has been here since 14 August, and the first full build on GitHub that we found with it is of 17 August. (All days are counted in UTC.)

**Which group.** The group in the text of 13 August is the group `E` of this page and of the registered Lean proof, with the letters `x` and `y` exchanged. The text of 13 August lists 42 relators. The Lean statement has 41, because `w^2 = 1` follows from the others: `d = t c t^(-1)` satisfies `d^2 = 1` and `d w d^(-1) = w^(-1)`, and `w` is central. The text of 13 August proves that `E` is not MF. It takes property (T) and the Kazhdan projection from the literature. The registered statement says in addition that `E` is sofic.

**Later texts have other examples.** On 24 August the manuscript `non_mf_groups_exist.tex` was rewritten around another group, the unit group of the binary Leavitt algebra. So whoever compares the present manuscript with the proof of 13 August will find a different main example in it.
