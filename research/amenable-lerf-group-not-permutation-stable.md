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
*Flexibly P-stable* is weaker: the homomorphism may act on a slightly larger set, with a ratio of sizes that tends to 1.

**Statement.** For every prime `p` there is a group `G` with three generators such that

1. `G` is an extension of a locally finite `p`-group by `Z`, and `G` modulo its center is metabelian. In particular
   `G` is solvable, hence amenable.
2. `G` is LERF.
3. `G` has a normal subgroup `N` such that the invariant random subgroup `delta_N` is not a limit of
   invariant random subgroups supported on subgroups of finite index.
4. `G` is not permutation stable, and not even flexibly permutation stable.

**The question it answers.** O. Becker, A. Lubotzky, A. Thom, *Stability and invariant random subgroups*, Duke Math.
J. 168 (2019), 2207--2234, arXiv:1801.08381, Question 8.6 (p. 22 of the arXiv version): "Is every amenable LERF group
P-stable?" The answer is no. In that paper the groups are finitely generated, as `G` is. A. Levit and A. Lubotzky,
arXiv:1909.11842v2, p. 4, repeat the question and give a partial positive answer: wreath products of two finitely generated
abelian groups, which are LERF, are permutation stable.

**Search.** We found no earlier answer on 2026-12-15 and 2026-12-16 in arXiv listings, Semantic Scholar's list of papers citing the source
and web searches. A second, independent search on 2026-12-16, also in zbMATH and DataCite, found none either.
MathSciNet and Google Scholar were not searched. We also asked whether known examples
together settle it. C. Eckhardt, arXiv:2501.07791v2, Theorems A and B, and C. Eckhardt, T. Shulman, arXiv:2207.01089v2, Theorem 5.23, have
residually finite amenable groups that are not stable, but those groups contain `Z[1/p]`. The subgroup `Z` of `Z[1/p]` is not closed in the profinite
topology, so they are not LERF.

**Related obstruction.** Eckhardt uses a normal subgroup whose trace is not a limit of finite-dimensional traces. The subgroup `N` here plays the
same role for permutations.

**Known before about LERF.** `G` modulo its center is a lamplighter group, the wreath product of `F_p^2` with `Z`. That it is LERF was known.
Y. de Cornulier proved it for `A wr Z` with any finitely generated abelian group `A` (*Finitely presented wreath products and double coset
decompositions*, Geom. Dedicata 122 (2006), 89--108; not opened, cited from Alperin). R. C. Alperin proved it for every wreath product of two finitely
generated abelian groups (*Metabelian wreath products are LERF*, https://arxiv.org/abs/math/0609611, Theorem 3). Step 3.1 of the proof shows the case
needed here again, directly. Steps 3.2 to 3.4 go from this quotient to `G`.

**The nearest known construction.** M. Chapman, Y. Dikstein and A. Lubotzky, https://arxiv.org/abs/2410.02913, Section 4, with a claim and a corollary that
they owe to C. Bodart: central extensions of the lamplighter group by a group of order two in which the commutator of two lamps depends only on their distance.
As they say, this family was used before by F. Fournier-Facio and A. Genevois (Proc. Amer. Math. Soc. 151 (2023); not opened). One of these groups is amenable
and not stable, but it is not residually finite, so it is not LERF. The group `G` here puts infinitely many patterns of distances together, each of them periodic.

**What it says about their discussion.** They show that in an amenable P-stable group every almost normal subgroup is
a limit of subgroups of finite index, in the space of subgroups, and they note that the converse would give a positive answer to
Question 8.6. In a LERF group every subgroup is such a limit. So the converse fails. This does not
touch the related question (*) of Arzhantseva and Paunescu quoted there (their Conjecture 1.2, in an equivalent form for amenable groups), whether a
finitely presented amenable group is P-stable if and only if every normal subgroup
is closed in the profinite topology: `G` is not finitely presented, and `N` is not closed.

**Limits.** `G` is not finitely presented: a finitely presented group that is locally finite by `Z` is finite by `Z`
(Bieri--Strebel), while here the locally finite kernel is infinite. Question 8.6 does not assume finite presentation. The
version for finitely presented groups is not settled here.
