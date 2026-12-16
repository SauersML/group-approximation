---
rg: 2
id: loch-ness-monster-abelianization-has-torsion
kind: claim
title: "The abelianization of the mapping class group of the surface of infinite genus with one end has elements of order 2"
artifacts:
  - research/artifacts/infinite-surfaces/octagon.svg
---

![An octagon with sides a a b b c c d d. The word abcd bounds only when it is taken twice](artifacts/infinite-surfaces/octagon.svg)

Let `L` be the surface of infinite genus with one end and without boundary (the Loch Ness monster), and `Map(L)` the group of its orientation-preserving homeomorphisms up to isotopy.

**Theorem.** The abelianization `H_1(Map(L); Z)` has elements of order 2. More precisely, it contains a direct sum of `2^(aleph_0)` groups with two elements, and no nontrivial element of this sum is the class of a mapping class with compact support. The same holds for `L` with one puncture.

**In plain words.** There is a symmetry of this surface that is not a product of commutators, but its square is, up to commutators, trivial. So it cannot be seen by any homomorphism to the real numbers. It comes from a surface with only one side.

**The idea.** Glue the sides of an octagon in the pattern `a a b b c c d d`. This gives a closed surface with one side, and the loop `abcd` on it bounds only if it is taken twice. Put images of this surface group into a free group: then `abcd` becomes a product of commutators, but the number of commutators that are needed is not bounded. The reason is a deep theorem: this surface group and the free group satisfy the same first-order sentences. A bound in the free group would be such a sentence, and it is false for the surface group. Now take rings around a point of `L`, one behind the other, and in the `k`-th ring a free group with an image for which more than `145 k` commutators are needed. The infinite product still has the property that its double is 0. If it were a product of `N` commutators, we could read off the `k`-th ring, for `k >= N`, that `145 k` commutators are enough there. The reading is done by the patterns of `loch-ness-monster-group-maps-onto-every-finite-group`, now with values in a free group.

**The question.** Chandran, Patel and Vlamis, [Infinite-type surfaces and mapping class groups: open problems](https://www.patelp.com/uploads/2/5/7/9/25792573/inftypeproblems.pdf), Question 2.4: "Does the mapping class group of the Loch Ness monster surface have any proper finite-index subgroups? Does the abelianization have any torsion?" The theorem answers the second half with yes. The first half is answered in `loch-ness-monster-group-has-index-two-subgroups`.

**Related questions.** Domat, [arXiv:2007.14929](https://arxiv.org/abs/2007.14929), Question 11.3, asks for torsion in the first homology of the closure of the compactly supported group of a surface of infinite type; for `L` this closure is `Map(L)`. Palmer and Wu, [arXiv:2212.11942](https://arxiv.org/abs/2212.11942), ask whether there is torsion that is not supported on a finite-type subsurface (Question 0.11) and whether there is an uncountable torsion subgroup (Question 0.12). For `L` the theorem gives both.

**What was known.**

- Domat and Dickmann, [arXiv:2007.14929](https://arxiv.org/abs/2007.14929), Theorem A.1: the abelianization of `Map(L)` is a direct sum of a rational vector space of dimension `2^(aleph_0)` and a group `B` whose divisible subgroups are all torsion.
- Palmer and Wu, Theorem C of the paper above: torsion in genus 2, an element of order 10.

**What stays open.** Is there torsion of odd order in the abelianization of `Map(L)`? Are there elements of order 4? Our elements come from surfaces with one side, and these give only order 2.

**Status.** Proved in `loch-ness-monster-abelianization-has-torsion-proof`, which uses the proofs of the two pages named above and, as a black box, the solution of Tarski's problem in the form of Guirardel, Levitt and Sklinos, [arXiv:2007.14148](https://arxiv.org/abs/2007.14148). Read by one fresh AI agent of the project, verdict "correct"; no human expert has read it. The reader found that our first source for one lemma proves the case that we need only in a sketch. It proposed the present source and proof of that lemma, which are now on the page, with its smaller points. It has not seen the text after these changes. It also tried to contradict the theorem and tested the lemma on small examples: it found commutator lengths 1, 2 and at least 3. The review is in `research-reviews/loch-ness-monster-abelianization-has-torsion-proof.md`. Searched on 16 December 2026 with WebSearch (torsion in the first homology of big mapping class groups, abelianization of products of free groups) and in the papers named above: we found no earlier answer. The paper of Barnea and Shelah on the abelianization of inverse limits, [arXiv:1608.02220](https://arxiv.org/abs/1608.02220), was seen only in a search extract. The problem list of the American Institute of Mathematics on surfaces of infinite type could not be opened.
