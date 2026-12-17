---
rg: 2
id: gem-dead-part-is-perfect
kind: claim
title: The part of a group that dies in every weakly sofic imitation is a perfect group, so a central element never dies alone
distinct_from:
  residually-solvable-by-weakly-sofic-is-weakly-sofic: that is the closure property under extensions; this is what it says about the elements that every weakly sofic model kills.
  weak-sofic-reflection-kernel-is-bounded-width-closure: that describes the same subgroup by closures of relator products; this describes its structure.
---

**Definition.** For a group `E` let `D(E)` be the intersection of all normal subgroups `N` of `E` with `E/N` weakly sofic. `E/D(E)` is residually weakly sofic, so it is
weakly sofic. So `D(E)` is the set of elements that die in every weakly sofic quotient of `E`, and `E` is weakly sofic if and only if `D(E) = 1`.

**Statement.**

1. `D(E)` is perfect: `D(E) = [D(E), D(E)]`.
2. Let `A` be a solvable normal subgroup of `E`, for example a central subgroup. If some `a != 1` in `A` lies in `D(E)`, then `E/A` is already not weakly sofic, and `D(E)` is not contained in `A`.
3. In particular let `c` be a central element of `E` that vanishes in every finite quotient. If `E/<c>` is weakly sofic, then `c` survives in some weakly sofic
   imitation of `E`, however `c` behaves in finite quotients.

**More is known now.** By `gem-weakly-sofic-groups-closed-under-extensions` also `D(D(E)) = D(E)`: the dead part has no weakly sofic quotient except the trivial one. That uses the theorem of Nikolov--Segal; parts 1 to 3 here do not need the closure under all extensions. What it means for the largest perfect subgroup is on
`gem-only-the-perfect-core-can-fail`.

**What it answers.** The question was: a central element `c` vanishes in every exact finite quotient; when does it vanish in every approximate one? Never by itself. It can only
be swept away as part of a perfect normal subgroup that is not central, and then the group below `c` had the same defect before `c` was added.

**What it excludes.** A group that is meant to defeat all imitations, weakly sofic ones included, cannot get this from an element of a central, abelian or solvable normal subgroup over a
quotient that can be imitated. For other rulers this is different: an abelian kernel over a residually finite quotient can be fatal for soficity (`kun-thom-nonsofic-wreath`, given a preprint).

**Credit.** An immediate consequence of `residually-solvable-by-weakly-sofic-is-weakly-sofic`. No separate literature search was made for this formulation.

For the case where the quotient is sofic there is a short elementary proof by counting paths: `gem-abelian-by-sofic-is-weakly-sofic`. The opposite operation, dividing by a central
subgroup, is not settled: `gem-central-quotients-of-weakly-sofic-groups`.
