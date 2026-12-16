---
rg: 2
id: space-filling-group-without-local-rules
kind: claim
title: Lamplighter-like groups are space-filling, and so there is a group that is computably but not finitary space-filling
distinct_from:
  bitar-periodic-rigidity-conjecture-is-false: that uses the same group of Li and GPT-6.2 Astra for a question on symmetries of colourings; this is about paths that fill the group, and its main part is a construction for all groups of this kind.
  closed-snakes-decidable-on-a-one-ended-group: that is about whether a program can find closed paths that obey given rules; this is about one long path that fills the group.
---
**In plain words.** A Hilbert curve walks through the plane lattice such that every long enough piece of it fills a big square. Which groups have such a curve? S. Barbieri and N. Bitar call them *space-filling* (*Space-filling groups*, arXiv:2611.36593v1, November 2026). The group is *computably* space-filling if a program can list what is forbidden for the curve, and *finitary* space-filling if finitely many local rules suffice. They ask (Question 6.4): "Is there a finitely generated group with decidable word problem which is computably space-filling but not finitary space-filling?" **Yes.** On the group of Wentao Li and GPT-6.2 Astra (December 2026) every finite list of local rules that can be kept can be kept by a colouring with only finitely many translates, so no finite list can force a filling curve. What was missing is the curve. We construct it, for this group and for every group that is built like the lamplighter group.

**Theorem.** Let `G` be a finitely generated group with an infinite locally finite normal subgroup `P` such that `G/P` is infinite cyclic. (Locally finite: finitely many elements always generate a finite group.)

1. `G` is space-filling.
2. If `G` has decidable word problem, then `G` is computably space-filling.

**Corollary.** The group of Li and GPT-6.2 Astra has decidable word problem, is computably space-filling and is not finitary space-filling.

The theorem also covers the lamplighter groups `F wr Z` with `F` finite and not trivial. By Theorem B of Barbieri and Bitar it passes to all finitely generated groups that are quasi-isometric to such a group (for item 2: if both groups have decidable word problem).

**Why it is true.** Picture the elements of `G` as columns of finite height: moving up and down is `t`, and at each height a finite group can change the column. Cut the group into finite blocks. A big block consists of many smaller blocks below, many smaller blocks above, and a thin layer between them. One would like to walk through the small blocks one after the other. That may be impossible, so some blocks must be crossed several times, and if this happens at every level again, some points are visited more and more often. The way out is to visit each block several times but to *share* the block between these visits: together they cover it once. This works at every level with the same constants, because the blocks are so well connected that a tree with at most four branches at each block joins them all. The second trick: each time the walk visits a block, it goes completely through one of the blocks of the next smaller size inside it. So no long piece of the walk is without a filled ball.

![Blocks, the layer between them, and one excursion](../research/artifacts/op-patterns/filling-tour.svg)

**What is whose.** The notion, the reduction from actions to paths in the Cayley graph, the lemma that bounded repetition can be removed, and the fact that no point of a space-filling system on a group that is not virtually cyclic has a finite orbit are in the paper of Barbieri and Bitar. The group and its property are from *A non-virtually-free group with decidable domino problem* by Wentao Li and GPT-6.2 Astra (draft of 7 December 2026, revised 10 December, github.com/VictorLiwentao/ballier-stein-domino, Theorem 1 and Proposition 5). The trees of small degree come from a theorem of S. Win (Graphs and Combinatorics 5 (1989), 201-205). Ours is the theorem above and the remark that the two fit together. Barbieri and Bitar had named another candidate, `F_2 x Z`; we say nothing about it.

**Status.** Proof written and read by AI agents, see the review of the proof page; no human expert has read it. The corollary rests on the paper of Li and GPT-6.2 Astra, which we did not check. The construction was also run by a program on the lamplighter group `Z/2 wr Z`, up to blocks with 106496 elements (`research/artifacts/op-patterns/fill_test.py`), with constants that are smaller than the proof needs. Of 120 runs at this size 114 were completed: all steps were legal, all 0-blocks were covered, and no point of them was visited more than 7 times. In 6 runs the small constants left no free block, and the program stopped. It does not test the detours into the boxes and the windows; the reader tested these separately in four runs. Searched on 16 December 2026 (web search, and the two papers): we found no earlier answer.

**Open.** (a) Is every finitely generated amenable group with one end space-filling? (Question 6.1 of Barbieri and Bitar asks this for all finitely generated groups with one end.) (b) Is the lamplighter group finitary space-filling? (c) Is there a finitely presented group as in Question 6.4?
