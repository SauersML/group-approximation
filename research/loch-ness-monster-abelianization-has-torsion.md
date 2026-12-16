---
rg: 2
id: loch-ness-monster-abelianization-has-torsion
kind: claim
title: "The abelianization of the mapping class group of the surface of infinite genus with one end has elements of order 2"
artifacts:
  - research/artifacts/infinite-surfaces/octagon.svg
---

![An octagon with sides a a b b c c d d. The word abcd bounds only when it is taken twice](artifacts/infinite-surfaces/octagon.svg)

Let `L` be the surface of infinite genus with one end and without boundary (the Loch Ness monster), and `Map(L)` the group of its orientation-preserving homeomorphisms up to isotopy. All statements on this page are about this group: classes that reverse the orientation are not in it.

**Theorem.** The abelianization `H_1(Map(L); Z)` has elements of order 2. More precisely, it contains a direct sum of `2^(aleph_0)` groups with two elements, and no nontrivial element of this sum is the class of a mapping class with compact support. The same holds for `L` with one puncture.

**A stronger statement.** Let `F` be the free group with two generators and `F^oo` the product of countably many copies of `F`. The kernel of `H_1(F^oo) -> H_1(F)^oo` embeds into `H_1(Map(L); Z)`. It contains all elements of finite order of `H_1(F^oo)`. So all torsion that infinite products of free groups have appears in the abelianization of `Map(L)`.

**In plain words.** There is a symmetry of this surface that is not a product of commutators, but its square is, up to commutators, trivial. So it cannot be seen by any homomorphism to the real numbers. It comes from a surface with only one side.

**The idea.** Glue the sides of an octagon in the pattern `a a b b c c d d`. This gives a closed surface with one side, and the loop `abcd` on it bounds only if it is taken twice. Put images of this surface group into a free group: then `abcd` becomes a product of commutators, but the number of commutators that are needed is not bounded. The reason is a deep theorem: this surface group and the free group satisfy the same first-order sentences. A bound in the free group would be such a sentence, and it is false for the surface group. Now take rings around a point of `L`, one behind the other, and in the `k`-th ring a free group with an image for which more than `145 k` commutators are needed. The infinite product still has the property that its double is 0. If it were a product of `N` commutators, we could read off the `k`-th ring, for `k >= N`, that `145 k` commutators are enough there. The reading is done by the patterns of `loch-ness-monster-group-maps-onto-every-finite-group`, now with values in a free group.

**The question.** Chandran, Patel and Vlamis, [Infinite-type surfaces and mapping class groups: open problems](https://www.patelp.com/uploads/2/5/7/9/25792573/inftypeproblems.pdf), Question 2.4: "Does the mapping class group of the Loch Ness monster surface have any proper finite-index subgroups? Does the abelianization have any torsion?" The theorem answers the second half with yes. The first half is answered in `loch-ness-monster-group-has-index-two-subgroups`. The list does not say whether its mapping class groups contain classes that reverse the orientation. We use the convention of Patel and Vlamis, [arXiv:1703.02665](https://arxiv.org/abs/1703.02665), p. 1: "The mapping class group, denoted Map(S), of a surface S is the group of orientation preserving homeomorphisms of S up to isotopy".

The [K3 problem list](https://bpb-us-e2.wpmucdn.com/websites.umass.edu/dist/b/22144/files/2026/04/K3-problem-list-watermarked.pdf#page=118) (2026, preliminary version), Problem 2.39, Remark (2), credits Domat with torsion in this abelianization. The arXiv version of Domat's paper ([v2](https://arxiv.org/abs/2007.14929v2)) asks as Question 11.3 whether the first homology of the closure of the compactly supported mapping class group has torsion elements. We have not seen the printed version. We give a proof here and do not claim to be the first.

**Related questions.** Domat, [arXiv:2007.14929](https://arxiv.org/abs/2007.14929), Question 11.3, asks for torsion in the first homology of the closure of the compactly supported group of a surface of infinite type; for `L` this closure is `Map(L)`. Palmer and Wu, [arXiv:2212.11942](https://arxiv.org/abs/2212.11942), ask whether there is torsion that is not supported on a finite-type subsurface (Question 0.11) and whether there is an uncountable torsion subgroup (Question 0.12). For `L` the theorem gives both.

**What was known.**

- Domat and Dickmann, [arXiv:2007.14929](https://arxiv.org/abs/2007.14929), Theorem A.1: the abelianization of `Map(L)` is a direct sum of a rational vector space of dimension `2^(aleph_0)` and a group `B` whose divisible subgroups are all torsion.
- That `H_1(F^oo)` has elements of order 2 is known: Bartholdi, Fialkovski and Ivanov, *On commutator length in free groups*, [arXiv:1504.04261v5](https://arxiv.org/abs/1504.04261v5), section 1.2, who credit Kharlampovich and Myasnikov (2001). This is Lemma 1 of our proof. The way from there into `Map(L)` is the rest of the proof.
- Barnea and Shelah, *The abelianization of inverse limits of groups*, Israel J. Math. 227 (2018), [arXiv:1608.02220](https://arxiv.org/abs/1608.02220), Theorem 3.0.8: for every countable product of groups the kernel of the map above is a cotorsion group. By their Remark 3.0.9 it is not 0 for free groups.
- Palmer and Wu, [arXiv:2212.11942](https://arxiv.org/abs/2212.11942), Theorem C: torsion in genus 2, an element of order 10.

**What stays open.** Is there torsion of odd order in the abelianization of `Map(L)`? Are there elements of order 4? Our elements come from surfaces with one side, and these give only order 2. Bartholdi, Fialkovski and Ivanov (section 3.3) call it unknown whether `H_1(F^oo)` has 3-torsion. If it has, then so has `H_1(Map(L); Z)`, by the stronger statement.

**Status.** Proved in `loch-ness-monster-abelianization-has-torsion-proof`, which uses the proofs of the two pages named above and, as a black box, the solution of Tarski's problem in the form of Guirardel, Levitt and Sklinos, [arXiv:2007.14148](https://arxiv.org/abs/2007.14148). Read by one fresh AI agent of the project, verdict "correct"; no human expert has read it. The reader found that our first source for one lemma proves the case that we need only in a sketch. It proposed the present source and proof of that lemma, which are now on the page, with its smaller points. It has not seen the text after these changes. The stronger statement was suggested later by another agent, who also found that Lemma 1 is in print; the author of the page checked it, the reader has not seen it. The reader also tried to contradict the theorem and tested the lemma on small examples: it found commutator lengths 1, 2 and at least 3. The review is in `research-reviews/loch-ness-monster-abelianization-has-torsion-proof.md`. Searched on 16 December 2026 with WebSearch (torsion in the first homology of big mapping class groups, abelianization of products of free groups) and in the papers named above. The [problem list of the American Institute of Mathematics](http://aimpl.org/genusinfinity/4/) on surfaces of infinite type asks for finite non-abelian quotients of `PMap(S)` or `Map(S)` (Problem 4.35).
