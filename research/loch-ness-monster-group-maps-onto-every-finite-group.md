---
rg: 2
id: loch-ness-monster-group-maps-onto-every-finite-group
kind: claim
title: "Every finite group is a quotient of the mapping class group of the surface of infinite genus with one end"
artifacts:
  - research/artifacts/infinite-surfaces/tripod.svg
---

![Three ways between three points. Each pattern on the way carries a group element. The part b is met forwards on the first way and backwards on the second, so it cancels](artifacts/infinite-surfaces/tripod.svg)

Let `L` be the surface of infinite genus with one end and without boundary (the Loch Ness monster), and `Map(L)` the group of its orientation-preserving homeomorphisms up to isotopy.

**Theorem.** For every finite group `G` there is a surjective homomorphism `Map(L) -> G`. It is trivial on all mapping classes with compact support, so its kernel is dense.

The same holds for `L` with one puncture.

**In plain words.** A symmetry of this surface can be given a "colour" from any finite group you like, so that colours multiply when symmetries are composed. Every colour occurs. A symmetry that moves only a bounded part of the surface always has the trivial colour. As for the signs in `loch-ness-monster-group-has-index-two-subgroups`, there is no formula: the colours exist by the axiom of choice.

**The idea.** Take rings around a point, one behind the other, and in the `k`-th ring `k` places for a group element. Every pattern in the ring carries an element of `G` and belongs to one of the `k` places. For a symmetry `h`, walk from a base point to its image and multiply, for each place, the elements of the patterns that you meet, in this order; a pattern met backwards counts with the inverse. The walk for a product `ab` is the walk for `a` followed by that for `b`, except that a common piece is walked forwards and then backwards. That piece cancels, also when `G` is not commutative. Errors arise only near the middle of the triangle, in at most six places, for every `k`. An ultrafilter forgets them.

**The questions.** Chandran, Patel and Vlamis, [Infinite-type surfaces and mapping class groups: open problems](https://www.patelp.com/uploads/2/5/7/9/25792573/inftypeproblems.pdf):

- Question 2.8: "Does there exist a single mapping class group for which every countable (or finite) group is a quotient?" For finite groups: yes, `Map(L)`. For all countable groups `Map(L)` is not such a group: by Lanier and Vlamis, [arXiv:2105.11280](https://arxiv.org/abs/2105.11280), Corollary 1.1, every homomorphism from `Map(L)` to the integers or to a free group is trivial. Other surfaces are not decided here.
- Question 2.7: "Does there exist a finite (or countable) group that is not the quotient of a (finite-index subgroup of a) mapping class group of an infinite-genus surface?" For finite groups: no. (With finite-index subgroups this is easy, by permuting `n` equal ends.) For countable groups the theorem says nothing.
- Question 2.3: "Given a finite- or countable-index subgroup of a mapping class group is it necessarily a pullback of a finite- or countable-index subgroup of either the homeomorphism group of the end space or the abelianization of the mapping class group?" No, already for finite index: `L` has only one end, and the kernel of a homomorphism onto the alternating group `A_5` does not contain the commutator subgroup.
- Question 2.4, on finite-index subgroups of `Map(L)`: there are many, also normal ones with a simple non-commutative quotient.

**What was known.**

- Patel and Vlamis, [arXiv:1703.02665](https://arxiv.org/abs/1703.02665), Proposition 4.6: the group of mapping classes with compact support has no finite quotients. So every homomorphism from `Map(L)` to a finite group is trivial there, not only ours.
- Dickmann, [arXiv:2306.02599](https://arxiv.org/abs/2306.02599), Corollary 1.1: for discs with handles, which have noncompact boundary, the closure of the compactly supported group has no proper subgroups of finite index. So our homomorphisms are trivial on half-planes with handles in `L`.
- Domat, with an appendix by Domat and Dickmann, [arXiv:2007.14929](https://arxiv.org/abs/2007.14929), Theorem A.1: `Map(L)` has a very large abelianization. This concerns commutative quotients only.
- The tools are the projection axioms of Bestvina, Bromberg and Fujiwara in the exact form of [arXiv:1711.08722](https://arxiv.org/abs/1711.08722).

**What stays open.** Which countable groups are quotients of `Map(L)`? Does the abelianization of `Map(L)` have torsion? The theorem gives elements of finite order in quotients, not in the abelianization.

**Status.** Proved in `loch-ness-monster-group-maps-onto-every-finite-group-proof`, which uses sections 1 to 3 of the proof page for index 2. Read by one fresh AI agent of the project, verdict "correct"; no human expert has read it. The reader found that a cited lemma does not say that its elements are pseudo-Anosov, and gave a short argument that closes this; it is now in the proof, with the reader's smaller points. The reader has not seen the text after these changes. It also tested the counting in a computer model (a free group with values in `S_3`). The review is in `research-reviews/loch-ness-monster-group-maps-onto-every-finite-group-proof.md`. Searched on 16 December 2026 with WebSearch (finite and countable quotients, finite-index subgroups, automatic continuity and abelianization of big mapping class groups) and in the papers named above: we found no earlier answer. The problem list of the American Institute of Mathematics on surfaces of infinite type could not be opened.
