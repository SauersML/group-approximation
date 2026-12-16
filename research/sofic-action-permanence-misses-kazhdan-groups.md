---
rg: 2
id: sofic-action-permanence-misses-kazhdan-groups
kind: claim
title: The recorded permanence operations for sofic actions reach no infinite Kazhdan group, and no group that contains one or is measure equivalent to a group containing one
distinct_from:
  sofic-action-permanence-stops-at-higher-l2-betti: that excludes groups by L2-Betti numbers in degrees at least 2; this excludes groups by property (T), and it shows that SL_3(Z) is not in S_0, which that claim leaves open.
  kazhdan-groups-admit-no-treeable-free-action: that is the theorem of Adams and Spatzier for treeable actions; this is about everything built from treeable and amenable groups by the recorded operations.
---

`S_0` is as in `sofic-action-permanence-stops-at-higher-l2-betti`: the smallest class of countable groups that contains the amenable and the treeable groups and is closed under subgroups, measure equivalence, amalgams and HNN extensions over amenable subgroups, extensions with amenable quotient, and increasing unions. All p.m.p. actions of a group in `S_0` are sofic.

A *Kazhdan relation* is an ergodic p.m.p. countable equivalence relation on a standard probability space with infinite classes and property (T) in the sense of Zimmer. Let `K` be the class of countable groups `G` such that no Kazhdan relation has a cocycle into `G` with trivial kernel.

**Statement.**

1. `K` contains all countable groups with the Haagerup property and all treeable groups. It is closed under subgroups, measure equivalence, and extensions with Haagerup quotient. If `G` acts without inversions on a countable tree and all vertex stabilizers are in `K`, then `G` is in `K`; no condition on the edge stabilizers is needed.
2. `S_0` is contained in `K`.
3. No infinite group with property (T) is in `K`. So if `G` is in `S_0`, then no subgroup of `G`, and no subgroup of a group measure equivalent to `G`, is infinite with property (T).

**What it means.** `SL_d(Z)`, `d >= 3`, is not in `S_0`. More generally, the operations recorded here for proving that all actions of a group are sofic never reach an infinite Kazhdan group. This is a second obstruction next to the Betti numbers. `F_2 x F_2` has the Haagerup property, so it is in `K` and this obstruction does not see it; `b_2 = 1` shows that it is not in `S_0`.

**What does not follow.** The claim does not say that an infinite Kazhdan group has a nonsofic action. For `SL_3(Z)` this stays open. It limits the recorded operations and not other methods. It is not claimed that groups in `K` have only sofic actions, or that a group outside `K` contains an infinite Kazhdan group.

**Credit.** The tools are fixed point theorems for property (T) relations: Adams and Spatzier, *Kazhdan groups, cocycles and trees*, Amer. J. Math. 112 (1990), for trees; Jolissaint for Haagerup targets; both in the form given by Anantharaman-Delaroche, *Cohomology of property T groupoids and applications*, https://arxiv.org/abs/math/0308158. That treeable groups have the Haagerup property is due to Ueda, https://arxiv.org/abs/math/0504262, Proposition 2.5, using a result of Jolissaint; the proof does not use it. Two precedents: Kazhdan groups are not measure equivalent to groups that split nontrivially (see Gaboriau, https://arxiv.org/abs/math/0503181), and Guirardel, Horbez and Lecureux, https://arxiv.org/abs/2005.07477, Propositions 3.9 and 3.10, pass cocycle rigidity to finite index overgroups and extensions of the target by a similar argument. A limited search found neither the class `K` with these properties nor the statement in print.
