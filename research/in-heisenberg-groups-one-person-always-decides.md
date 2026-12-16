---
rg: 2
id: in-heisenberg-groups-one-person-always-decides
kind: claim
title: In a Heisenberg group every rule by which K people choose a meeting place, if no person can move it by more than a constant times their own way, follows one single person, the same one at all places and scales
artifacts: []
distinct_from:
  heisenberg-groups-have-no-midpoints-for-pairs: there the rule is symmetric, and the conclusion is that it does not exist; here it need not be symmetric, and the conclusion is that it is the rule of one person. For symmetric rules this page gives that theorem again, with the same conservation law.
  nilpotent-groups-with-stable-midpoints-are-abelian: there symmetric rules are excluded in all nilpotent groups that are not virtually abelian; here only Heisenberg groups are treated, but all rules without symmetry are determined.
  groups-where-a-crowd-can-meet-with-nobody-in-charge: there each influence is below 1; here the influences may be any finite numbers.
---
**Not a new branch.** This repository already had this branch: `notes/new-branches/centres-of-finite-sets.md`. For symmetric rules the theorem that no such rule exists is there, for Heisenberg groups and for all nilpotent groups that are not virtually abelian. The proof here uses the same conservation law, a theorem of Kleiner, Müller and Xie. This page was written without knowledge of that branch. What it adds is the case without symmetry: which rules there are.

## Theorem

Let N be a Heisenberg group of any dimension with its Carnot metric, and K >= 1.

1. If M: N^K -> N is Lipschitz and M(x,...,x) = x for all x, then there is one i with M(x_1,...,x_K) = x_i for all x_1,...,x_K.
2. Let Γ be a discrete Heisenberg group with a word metric. Let m: Γ^K -> Γ be a map such that m(x,...,x) stays within one fixed distance of x, and such that the meeting place moves at most λd + C whenever one person alone moves by d, with some finite numbers λ and C. Then there is one person i, the same at all places and scales, such that for every ε > 0 there is a C_ε with

   d(m(x_1,...,x_K), x_i) <= ε·diam{x_1,...,x_K} + C_ε for all x_1,...,x_K.

Proof: `in-heisenberg-groups-one-person-always-decides-proof`.

**What it says.** It has the shape of Arrow's theorem on elections. Arrow asks for a fair rule, writes down a few harmless conditions, and finds that only a dictator satisfies them. Here the only conditions are that the crowd stays where it is if all agree, and that nobody can move the meeting place by more than a constant times their own way. In a plane there are very many such rules, for example every weighted average. In the Heisenberg group, seen from far away, there are exactly K.

**Why.** Under a microscope the rule becomes a product of homomorphisms, one for each person, and their images commute. A Heisenberg group has no two large commuting parts. So at almost every point at most one person counts. The conservation law says that this person cannot change from place to place. And somebody must count, because the rule has to follow the crowd when all walk together.

**The error is not always bounded.** x_1 z^k, with z central and k the integer part of d(x_1,x_2), is such a rule. **Finite influence is needed.** x·exp(½ log(x⁻¹y)) is a symmetric rule for two people, with infinite influence.

## Open

1. Must everybody except i have influence 0 in part 2?
2. For which other nilpotent groups is the theorem true? In a direct product of two groups one person can decide the first coordinate and another one the second. The natural guess is that the theorem holds for every non-abelian Carnot group that is not a direct product. The step in the proof of `nilpotent-groups-with-stable-midpoints-are-abelian` that splits a group into commuting parts is the likely tool. We have not worked this out.

## Known before

The pullback theorem is Theorem 4.2 of B. Kleiner, S. Müller and X. Xie ([arXiv:2004.09271](https://arxiv.org/abs/2004.09271)). They use it for the rigidity of maps between products (Section 7), where the derivative is assumed to be an isomorphism. Lipschitz retractions from the pairs of points of a space X to X are studied by Kovalev, Akofor and Bačák; by part 1 there is none for Heisenberg groups, and this is also in `heisenberg-groups-have-no-midpoints-for-pairs`. What we searched is listed on the page `groups-where-a-crowd-can-meet-with-nobody-in-charge`. We found no earlier version of the theorem for rules without symmetry.

## Attempts

In the first version part 2 was only stated as a consequence of part 1. A reader found that this is a gap: the limit argument gives a person for each ball, and one must still show that it is the same person for all balls. The proof now does this by comparing neighbouring balls.

## Status

Proved on paper; written by an AI. One AI reader read it and found the gap named above. After the repair another AI agent (ga-tarski) read everything line by line and found it correct; the verdict and the list of what was not checked are in `research-reviews/in-heisenberg-groups-one-person-always-decides-proof.md`. No human expert has read it, and nothing is formalized.
