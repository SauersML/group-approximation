---
rg: 2
id: condensed-is-not-a-quasi-isometry-invariant
kind: claim
title: "Being condensed is not a quasi-isometry invariant (Kharlampovich, Miasnikov and Osin, March 2026); another example, where the quotient by a central subgroup of order 2 is condensed and the group is not"
distinct_from:
  condensed-is-not-an-elementary-property: "That is the other half of Osin's question, about groups with the same first-order theory. It is open for us."
---

That being condensed is not a quasi-isometry invariant was proved by O. Kharlampovich, A. Miasnikov and D. Osin in March 2026 ([arXiv:2603.15864](https://arxiv.org/abs/2603.15864)). This page has another example, with a property that theirs does not have: the *quotient* by a central subgroup of order 2 is condensed, and the group itself is not.

A finitely generated group is *condensed* (Osin) if the set of all its markings, in the space of finitely generated marked groups, has no isolated point. In words: every finite piece of information about a generating tuple also fits a generating tuple that is really different, one that no automorphism takes to the first.

**The question.** D. Osin, *A topological zero-one law and elementary equivalence of finitely generated groups*, Ann. Pure Appl. Logic 172 (2021), 102915, [arXiv:2004.07479](https://arxiv.org/abs/2004.07479), Question 7.2: "Is the property of being condensed invariant under elementary equivalence of finitely generated groups? Is it geometric (i.e., invariant under quasi-isometry)?"

**The second half was answered in March 2026**, with no, by O. Kharlampovich, A. Miasnikov and D. Osin, *On the first-order genus of wreath products and their central extensions*, [arXiv:2603.15864](https://arxiv.org/abs/2603.15864). They have a condensed group with a central subgroup of order 2 and quotient `Z^2 wr Z`. The quotient is metabelian, so it is not condensed. We found the example below without knowing their paper. It is not needed to answer the question.

**The other example.** For a set `X` of whole numbers let `G_X` be the group with generators `a, b, d` and the relations: `a^2 = b^2 = 1`; the elements `a_i = d^i a d^-i` commute with each other, and so do the elements `b_j = d^-j b d^j`; the commutator `[a_i, b_j]` depends only on `i + j`, and it is a central element `z_(i+j)`; and `z_k = 1` for all `k` not in `X`. So `X` is written into the centre. Let

    X = all k != 0 that are divisible by 2 an even number of times,      Y = X with 2 added.

**Theorem.** `G_X` is condensed and `G_Y` is not. `G_X` is the quotient of `G_Y` by the central subgroup `{1, z_2}`. So the two groups are quasi-isometric. Both are solvable.

**Why.** Shifting the set `X` gives an isomorphic group with another marking. `X` looks like its own shifts by large odd powers of 2 on longer and longer intervals, so the marking of `G_X` is a limit of different ones. In `Y` the number 2 is a landmark that occurs nowhere else: it sits in the only run `1, 2, 3, 4, 5` between two gaps. A list of 12 equations and inequations about `a, b, d` finds this landmark, and it determines the marking of `G_Y`. Here an extension is not condensed and its quotient is; in the example of Kharlampovich, Miasnikov and Osin it is the other way round.

**Status.** Proved in `condensed-is-not-a-quasi-isometry-invariant-proof`. One AI agent that had not seen it before read it line by line and found it correct, with one small repair; no human expert has read it. The answer to the question is not new, see above. For the first half of the question we found no answer in ten searches and in the text of arXiv:2603.15864; see `condensed-is-not-an-elementary-property`.
