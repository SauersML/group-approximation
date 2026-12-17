---
rg: 2
id: cat0-subgroups-with-a-law-are-virtually-abelian
kind: claim
title: "A subgroup of a CAT(0) group that satisfies a group law is virtually abelian; every other subgroup contains, for each r, two elements without a relation of length at most r"
distinct_from:
  cat0-group-solvable-subgroups-are-virtually-abelian: "That page is the classical theorem for solvable subgroups; this one covers every law, for example bounded exponent, and says what is left when there is no law."
  izeki-karlsson-torsion-groups-fix-cat0-points: "That page is about torsion groups of subexponential growth; this one is about groups with a law, of any growth, inside CAT(0) groups."
---

A *CAT(0) group* is a group with a proper cocompact action by isometries on a proper CAT(0) space. A *law* is a nontrivial word `w(x_1,...,x_k)` of a free group that is trivial for all choices of elements.

**Theorem.** Let `H` be a subgroup of a CAT(0) group. If `H` is not virtually abelian, then for every `r` there are `a, b in H` such that no nontrivial reduced word of length at most `r` in `a, b` is trivial. In particular a subgroup that satisfies a law is virtually abelian.

**In plain words.** This is the Tits alternative up to any finite length: a subgroup is virtually abelian, or it has pairs that look free as far as one wants. It does not say that one pair is free. That step is the open question `cat0-groups-satisfy-the-tits-alternative`.

**Whose idea it is.** The main step is the block-swap lemma of Hou, Izeki, Ji, Karlsson and Wu, [arXiv:2603.26158](https://arxiv.org/abs/2603.26158) (version 2, September 2026), Lemma 3.2. They use it for groups of bounded exponent and prove that torsion subgroups of CAT(0) groups are finite. We only observe that their argument works for every law, with two blocks for each letter.

**What we searched** (16 December 2026): this repository and two web searches with the words CAT(0) group, law, identity, girth, zero drift. We found no statement of the theorem.

**Status.** Proved in `cat0-subgroups-with-a-law-are-virtually-abelian-proof` from published results and one preprint; no human referee.
