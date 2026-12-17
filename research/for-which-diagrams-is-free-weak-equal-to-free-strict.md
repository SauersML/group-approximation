---
rg: 2
id: for-which-diagrams-is-free-weak-equal-to-free-strict
kind: claim
title: "Question: for exactly which diagrams is the free weak category the free strict one?"
---

**Open question.** Written down on 17 December 2026 by an AI agent, with an idea for the answer. One AI reader went through a draft proof of it and found no error in the expected answer, but gaps in the proof, listed below. They are not closed, so this is not a theorem. No human has checked it. Parts of the idea are in print, see below.

**Question.** Let `X` be a torsion-free complex (S. Forest, arXiv:1903.00282). Find the exact condition on `X` under which the free weak category on `X` is the free strict one, equivalently under which `Sd(u)` (T. Campion, arXiv:2311.00200, Definition 4.1) is contractible for each cell `u` that is neither an atom nor an identity.

**What is known here.** Without rings it holds: `pasting-without-rings-is-contractible`. One ring of three atoms can spoil it: `ring-of-three-atoms-free-weak-not-strict`.

**In print.** Zhenyu Sun, *Counterexamples to homotopical pasting for positive polygraphs*, Zenodo 25218849, 15 December 2026. Theorem 3.2: when a positive polygraph is built up dimension by dimension, free weak and free strict agree at a stage exactly if, for each new composite, the space of its proper *rectangular* presentations is contractible. Lemma 4.3: for a class of arrays of dimension 4 this space is contractible or a sphere, with the same formula for the dimension as below. We had written down the idea separately and saw the preprint afterwards. Open, as far as we know, is the same for all torsion-free complexes.

**Idea.** Go through the directions from the top down. In direction `k` some pieces of `u` come before others. If pieces block each other in a ring, no cut in direction `k` separates them, so tie them together and treat them as one piece in all lower directions.
- If in some direction one piece really comes before another, first "before" and then "after" should contract `Sd(u)` to a point.
- If this happens in no direction, call `u` *knotted*. Then the pieces are points that move freely, and only "all at the same place" is forbidden. So `Sd(u)` should be a sphere of dimension `N - 1`, with `N` the sum over `k` of (number `c_k` of tied pieces in direction `k`) - 1.

**Expected answer.** Free weak = free strict exactly if no cell of `X` is knotted. For the ring of three atoms `N = 2`, and `Sd(u)` is a circle, as proved there.

**What is missing.**
- That in a torsion-free complex the steps of a cell can be done in every order that respects "before". Forest's gluing theorem (arXiv:1903.00282, Theorem 2.1.1) should give it.
- That `N` is at least 1, so that a knotted cell has a cut at all. This should follow from Forest's freeness result (Corollary 2.4.2).
- For "only if": that one may replace `X` by the part of `X` that a knotted cell uses. Sun's Corollary 3.4 is of this kind.
- For "if": Campion's Theorem 5.11 attaches only the cells of the highest dimension, so it has to be used for each skeleton of `X`. Sun's Theorem 3.2 would do, if rectangular presentations and `Sd(u)` give the same space.
