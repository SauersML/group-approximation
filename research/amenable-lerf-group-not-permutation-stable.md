---
rg: 2
id: amenable-lerf-group-not-permutation-stable
kind: claim
title: For every prime p there is a three-generator amenable LERF group, center-by-metabelian and locally finite by Z, that is not permutation stable
distinct_from:
  z-one-half-is-frobenius-stable-with-nonzero-h2: that is about stability in the unnormalized Frobenius norm; this is about permutations with the normalized Hamming metric.
  unstable-group-with-linear-query-tester: that is a group that is not residually finite; here every finitely generated subgroup is closed in the profinite topology.
---
A group is *LERF* if every finitely generated subgroup is closed in the profinite topology, that is, is an
intersection of subgroups of finite index. *Permutation stable* (P-stable) means that every almost homomorphism to
finite symmetric groups with the normalized Hamming metric is close to a homomorphism to the same symmetric groups.

**Statement.** For every prime `p` there is a group `G` with three generators such that

1. `G` is an extension of a locally finite `p`-group by `Z`, and `G` modulo its center is metabelian. In particular
   `G` is solvable, hence amenable.
2. `G` is LERF.
3. `G` has a normal subgroup `N` such that the invariant random subgroup `delta_N` is not a limit of
   invariant random subgroups supported on subgroups of finite index. So `G` is not permutation stable.

**The question it answers.** O. Becker, A. Lubotzky, A. Thom, *Stability and invariant random subgroups*, Duke Math.
J. 168 (2019), 2207--2234, arXiv:1801.08381, Question 8.6 (p. 2231 in the journal): "Is every amenable LERF group
P-stable?" The answer is no. In that paper the groups are finitely generated, as `G` is.
We found no earlier answer in arXiv and web searches on 2026-12-15.

**What it says about their discussion.** They show that in an amenable P-stable group every almost normal subgroup is
a limit of subgroups of finite index, in the space of subgroups, and they ask in effect whether the converse holds. In
a LERF group every subgroup is such a limit. So the converse fails. This does not
touch the question (*) printed after it, which goes back to Arzhantseva and Paunescu, whether a finitely presented amenable group is P-stable if and only if every normal subgroup
is closed in the profinite topology: `G` is not finitely presented, and `N` is not closed.

**Limits.** `G` is not finitely presented: a finitely presented group that is locally finite by `Z` is finite by `Z`
(Bieri--Strebel), while here the locally finite kernel is infinite. Question 8.6 does not assume finite presentation. The
version for finitely presented groups is not settled here.
