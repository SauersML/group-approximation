---
rg: 2
id: sacks-embedding-conjecture-is-independent-of-zfc
kind: claim
title: "Whether every locally countable partial order of size at most the continuum embeds in the Turing degrees is independent of ZFC (Srinivasan)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Keshav Srinivasan, [*Sacks's embedding conjecture is independent of ZFC*](https://arxiv.org/abs/2612.23456), arXiv 2612.23456v1, 14 December 2026, Theorem 1.1 and Appendix A.

**Statement.** A partial order is locally countable if every element has only countably many elements below it. Let SE be the statement "every locally countable partial order of size at most the continuum has an order embedding into the Turing degrees".
1. If ZFC is consistent, then ZFC proves neither SE nor its negation.
2. The continuum hypothesis implies SE (Sacks). In the extension of a model of ZFC by the countable-support product of `(2^{ℵ_0})^+` copies of the Sacks forcing of the ground model, some locally countable order of height three and of size continuum does not embed.
3. ZFC proves that every locally countable partial order of size at most the dominating number embeds.

**The question it answers.** Sacks's conjecture of 1963. According to the paper it was the last open one of the six conjectures in the first edition of his *Degrees of Unsolvability*.

**What it gives us.** By `every-turing-degree-is-a-simple-kazhdan-lef-word-problem` every Turing degree is the degree of the word problem of a finitely generated group. So the same independence holds for finitely generated groups, ordered by the difficulty of their word problems, with groups of equal difficulty identified: this is the same order. That this order has no symmetry except the identity is a theorem of ZFC (`turing-degrees-are-rigid`).
