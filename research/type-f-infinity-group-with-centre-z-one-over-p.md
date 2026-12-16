---
rg: 2
id: type-f-infinity-group-with-centre-z-one-over-p
kind: claim
title: "For every prime p there is a torsion-free group of type F_∞ whose centre is Z[1/p]; so a group of type FP_∞ need not have a finitely generated centre, which answers a question of Bieri (1980)"
distinct_from:
  centre-fg-if-one-even-betti-of-quotient-vanishes: that gives conditions under which the centre is finitely generated; here the centre is not finitely generated, for a group of infinite cohomological dimension
---

A group is of type `F_∞` if it has a classifying space with finitely many cells in every dimension. This implies type `FP_∞`.

**Theorem.** Let `p` be a prime. There is a torsion-free group `𝒯_p` of type `F_∞` whose centre is isomorphic to `Z[1/p]`. The quotient of `𝒯_p` by the central subgroup `Z` of `Z[1/p]` is of type `F_∞` too, and its centre is the Prüfer group `Z[1/p]/Z`.

Route: `type-f-infinity-group-with-centre-z-one-over-p-pf`.

**How far this is from print: a short step.** H. Abels and K. S. Brown (*Finiteness properties of solvable S-arithmetic groups: an example*, J. Pure Appl. Algebra 44 (1987)) had for every `n` a group of type `F_n` with this centre; that the centre is `Z[1/p]` is written out in R. Bieri, Y. Cornulier, L. Guyot and R. Strebel, *Infinite presentability of groups and condensation*, arXiv:1010.0271, in the section on the groups of Abels. None of these groups is of type `F_∞`. The way to glue them into one group of type `F_∞` is due to S. Witzel and M. Zaremsky (arXiv:1405.5491): their Theorem 7.3 and Propositions 5.9 and 8.3 give almost everything. Our step is to leave the two outer indices alone.

**Groups of type F stay open.** Whether a group with a finite classifying space can have a centre that is not finitely generated is Question 2.5 of I. Belegradek, arXiv:1208.5220. The group here has infinite cohomological dimension and says nothing about it.

**The question.** R. Bieri, *A connection between the integral homology and the centre of a rational linear group*, Math. Z. 170 (1980), 263--266, proves that every `Q`-linear group of type `(FP)_∞` has a finitely generated centre, and writes on page 264:

> It would be highly interesting to know whether in fact every group of type (FP)_∞ has finitely generated centre.

The answer is no. A second group with this centre, of type `FP_∞`, is on the page `finitary-matrix-group-with-centre-z-one-over-p`; the proof there quotes no theorem.

This agrees with Bieri's theorem: `𝒯_p` is not linear over `Q`. It is not linear over any field, because it contains Thompson's group `F`. (`F` is finitely generated and not residually finite, and finitely generated linear groups are residually finite.) The pieces `G_n` below are linear over `Q`, and none of them is of type `FP_∞`.

**The group.** Let `G_n` be the group of upper triangular matrices over `Z[1/p]` with rows and columns `0, 1, ..., n+1`, whose diagonal entries are powers of `p`, the first and the last one being 1. This is, up to finite index, a group of H. Abels. Its centre `Z[1/p]` sits in the upper right corner. It is of type `F_n` but not `F_{n+1}`.
S. Witzel and M. Zaremsky (*Thompson groups for systems of groups, and their finiteness properties*, Groups Geom. Dyn. 12 (2018), arXiv:1405.5491) glue such groups along the splittings of an interval into one group of Thompson type: an element is a triple `[T, A, U]` of two binary trees with `n` leaves and a matrix `A`, and splitting a leaf doubles the corresponding index of the matrix. They show that this can give a group of type `F_∞` although no single matrix group is.
In their group for the Abels groups the first and the last index are split as well. Then the corner entry moves, and the centre is lost. The only new idea here is to let the two outer indices alone: the trees have one leaf for each of the *inner* indices `1, ..., n`. Then the corner entry never moves, and `Z[1/p]` stays central in the whole group.

**Why this is possible although each piece fails.** `𝒯_p` contains all the groups `G_n`, with the same centre. It acts on a contractible complex with stabilizers `G_n`, and in Brown's criterion the stabilizers `G_n` for small `n` can be ignored.

**Finitely presented groups** can have much larger centres. There is a finitely presented group with solvable word problem whose centre contains every countable abelian group (A. Ould Houcine; quoted in arXiv:1208.5220, Remark 2.6).

**What is not claimed.** `𝒯_p` contains Thompson's group `F`, so it has infinite cohomological dimension. The questions whether a group of type F (I. Belegradek, arXiv:1208.5220, Question 2.5), or the group of a closed aspherical manifold, can have a centre that is not finitely generated stay open (see `centre-fg-if-one-even-betti-of-quotient-vanishes`). By Theorem 1 there, all groups `H_{2k}(𝒯_p/Z[1/p]; Q)`, `k >= 1`, are non-zero.

**Can it be put together from known results?** Mostly yes. The finiteness properties of the groups `G_n` are a theorem of Abels and Brown (1987). The group of Thompson type, the complex and the criterion are those of Witzel and Zaremsky. Our complexes are, up to the choice of the units, complexes that already occur in their Section 8, with all edges except the first and the last one, and the number we get is the one in their Proposition 8.3; we give a separate proof by linear algebra.
There is a shorter way for a reader who has their paper at hand. Their Proposition 8.3 is stated for every set of allowed edges, for the groups `B_n(R)`, and before their Theorem 8.10 they say that the same arguments work for the Abels groups. Allow all edges except the two outer ones. Then their Theorem 7.3 and Proposition 5.9 give type `F_∞`, and Step 4 of our proof is not needed. (Step 3 and Step 4 of the route say which two points in the quoted statements need care.)
That a central element which all splitting maps respect stays central in the whole group was used before: J. Bashwinger and M. Zaremsky, arXiv:2104.04826, Proposition 3.8 (direct powers of a group with a centre) and Section 4 (scalar matrices). There the centre of the result is the centre of the first group or the group of units, so this gives no answer to the question. New, as far as we know, are the choice of the inner indices for the Abels groups and the answer to the question.

## Status

The proof was written by an AI and read by one AI referee who did not write it; see `research-reviews/type-f-infinity-group-with-centre-z-one-over-p-pf.md`. The verdict was "correct after small repairs". The referee derived all lemmas again, tested the splitting maps and the complexes by small computer calculations, and found one wrong formula and one quoted lemma that needs a stronger hypothesis, as A. Genevois, A. Lonjou and C. Urech explain in arXiv:2010.07225, Lemma 5.19. Both are repaired in the text, in the way the referee proposed. The same referee then read the repaired text and found nothing more to change in the proof. Three remarks were added after that and were not read by the referee: the shorter way through the paper of Witzel and Zaremsky, the remark on finitely presented groups, and the example of one edge in Step 4 of the route, which is the referee's own. No human expert has reviewed it, and it is not formalized. The finiteness properties of the Abels groups, Brown's criterion and the construction of the complex by Witzel and Zaremsky are quoted and were not proved again.

**Searched** on 2026-12-16: this graph (titles and file names), and by web search: Bieri's question, groups of type `F_∞` or `FP_∞` with infinitely generated, divisible or quasi-cyclic centre, centres of Thompson groups from cloning systems, Zenodo and arXiv records on the subject. We found no earlier answer. We did not have a full list of the papers that cite Bieri's. For the group of Witzel and Zaremsky built from the Abels groups with all indices split, Proposition 4.6 of arXiv:2104.04826 says that all conjugacy classes except that of 1 are infinite, so its centre is trivial. Recent theorems embed all countable, or all recursively presented, groups into groups of type `FP_n`, `F_n` and `FP_∞` (L. Bartholdi and R. Mikhailov, arXiv:2609.37562, and work cited there). They do not speak about the centre of the large group.
