---
rg: 2
id: both-halves-of-the-aperiodic-rule-conjecture-fail
kind: claim
title: One end and a solvable word problem are neither enough nor necessary for a group to have local colouring rules that can be kept only without any symmetry
---
**The question.** On which infinite groups can one write down finitely many local colouring rules that can be kept, but only by colourings without any symmetry? In the language of the field: which finitely generated groups admit a strongly aperiodic subshift of finite type? Two things were known to stand in the way. If the group has more than one end, there are no such rules (D. B. Cohen, arXiv:1412.4572). If a program can list the trivial words, but cannot recognise them, there are none either (E. Jeandel, arXiv:1501.06831). The printed conjecture says that nothing else matters:

> "A finitely generated group G admits a strongly aperiodic SFT if and only if G is one-ended and has decidable word problem." (S. Esnay, U. Giocanti, E. Moutot, *Period-rigidity of one-relator groups*, arXiv:2502.03602v1, Conjecture 1. The same is Conjecture 2.13 in N. Bitar, *Realizability of subgroups by subshifts of finite type*, arXiv:2406.04132v1. Bitar adds that Jeandel's theorem does not exclude groups with undecidable word problem, and that "some researchers believe such groups exist".)

**Theorem.** Both halves fail.

1. There is a group with two generators, one end and decidable word problem that has no strongly aperiodic subshift of finite type. It can be chosen residually finite and not amenable (`decidable-domino-on-a-one-ended-nonamenable-group`).
2. There is a finitely generated group with one end and undecidable word problem that has a strongly aperiodic subshift of finite type: `G x Z^2` for a suitable simple group `G` with two generators (`never-periodic-rules-over-g-times-the-plane`).

**What the rules know about the group.** In the first example they know too little: whatever rules can be kept on the group can already be kept on a quotient that looks like a tree, so they do not notice the difference. In the second example they know more than any program: finitely many rules force the colouring to contain the full list of all trivial words, because the group itself makes every wrong list impossible.

![Left: two chains of tree-like groups squeeze a group between them. Right: a plane over each element checks the guess](../research/artifacts/op-patterns/both-halves.svg)

**Who did what.** Both halves can also be read off from work of others.

*Half 1* follows quickly from the group that W. Li published on 7 December 2026 (with GPT-6.2 Astra, github.com/VictorLiwentao/ballier-stein-domino), see the first page; that paper does not mention this conjecture. The method of building such groups in stages comes from L. Bartholdi and V. Salo (arXiv:2409.14525).

*Half 2* follows from two older theorems, and the example is simpler than ours. The AI reader of our proof found this. D. Osin (*Small cancellations over relatively hyperbolic groups and embedding theorems*, Ann. of Math. 172 (2010), arXiv:math/0411039v3, Corollary 1.3) showed that there are uncountably many torsion-free groups with two generators in which all elements other than 1 are conjugate. Jeandel (arXiv:1501.06831v2, Proposition 4.3) noticed that such a group `H` has a strongly aperiodic subshift of finite type with one rule: choose `a != 1` and demand, with three colours, that `g` and `ga` always differ. If `h != 1` were a symmetry of the colouring, write `h = g a g^(-1)`; then `ga = hg` would have the same colour as `g`. By Cohen's theorem `H` has one end, and only countably many of these groups have decidable word problem. We did not find this conclusion written down. S. Barbieri and N. Carrasco-Vargas announced, without proof, that such groups exist (arXiv:2406.12777v2, Section 6.4).

*What we add*: an example for half 1 that is not amenable, with a short proof; and for all groups of the form `G x Z^2` the exact condition, together with one rule list that works for all simple groups with two generators at once.

**Still open, as far as we know.** The conjecture for finitely presented groups. There the word problem must be decidable, and the question is whether one end and decidable word problem suffice.

**Status.** Proofs written and read by AI agents; no human expert has read them. Searched on 16 December 2026 as described on the two pages.
