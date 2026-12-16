---
rg: 2
id: defect-zero-does-not-imply-approximately-treeable
kind: claim
title: Approximately treeable groups have the Haagerup property, so the semidirect product of Z^2 with SL_2(Z) is not one of them, although almost all 2-cells of its Cayley complex can be saved
distinct_from:
  amenable-kernels-keep-tree-defect-zero: that gives defect zero for this group; this shows that no free action of it can be approximated by forests.
  kazhdan-groups-have-positive-tree-defect: that is about property (T) for the whole group, where also the defect is positive; for the relative property the two notions differ.
---

The *tree defect* and *defect zero* are defined in `broken-2-cells-at-least-second-l2-betti-number` and `amenable-kernels-keep-tree-defect-zero`. A group is *approximately treeable* if it has a free probability-measure-preserving action such that for every finite subset `D` of `G` and every `e > 0` there is a measurable forest in the orbit
relation for which, with probability at least `1 - e`, all points `gx` with `g` in `D` are in one component (Goldbring--Seward--Tucker-Drob, arXiv:2507.03195, Section 2.5).

**Theorem.**
1. Every approximately treeable group has the Haagerup property.
2. The semidirect product of `Z^2` with `SL_2(Z)` has defect zero and does not have the Haagerup property. So it is not approximately treeable.

**Picture.** There are two ways to turn a group into a tree. With forests one may leave out edges, but what is kept must be a true tree in the orbit. With detours one keeps all edges, and each may run far away. A forest measures distances in the group, and these distances go to infinity. That is the Haagerup property. With detours, a closed path far away
need not close in the tree, and no distance on the group comes out.

**What it means.**
- Approximately treeable groups have defect zero, and the converse is false.
- Approximate treeability does not survive amenable kernels; defect zero does.
- Defect zero does not imply the Haagerup property. But infinite groups with property (T) have positive defect (`kazhdan-groups-have-positive-tree-defect`).

**What is known and what is added.** For treeable groups statement 1 is known (see arXiv:1403.0688 and the references there). That free actions of this semidirect product with ergodic `Z^2` cannot be approximated by smaller relations in a nontrivial way is due to Gaboriau and Tucker-Drob (arXiv:1509.00247, Proposition 3.3(2)); they also
give amalgams over central subgroups with free actions that are not approximable by treeable relations (end of Section 4). The short proof of statement 1 was proposed by the reviewer. We found no earlier source for statement 1 in this form or for the comparison with the defect (searches of 2026-12-16, not exhaustive).

**Status.** Proved in `defect-zero-does-not-imply-approximately-treeable-proof`.
